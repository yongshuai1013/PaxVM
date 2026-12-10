// 0.9.177: host-orchestrated boot spike, segment 1
// (spec: paxvm-host-boot-spike-spec-2026-12-10.md
// sections 3, 4, 5.1, 5.2). With --host-boot the
// guest init binary never runs: W0 performs the boot
// sequence itself (mkdir skeleton, property area
// build + static load in init's exact order, socket
// pre-creation) and spawns the ten hardcoded services
// as its own traced children, restarting them with
// init's semantics.
// 0.9.179: segment 2 (spec 5.3/5.4) -- the property
// socket service: /dev/socket/property_service
// stream listener, prop_msg protocol, check_perms /
// check_control_perms transcribed from GB
// property_service.c, ctl.start/stop/restart routed
// to the launcher, and the one property trigger
// (service.bootanim.exit=1 stops bootanimation).
// Peer identity comes from the vcreds book, the same
// ledger patch_peercred rewrites SO_PEERCRED from.
// Without the flag none of this code runs and the
// init path is byte-for-byte the old behaviour.

use super::*;
use std::collections::HashSet;
use std::ffi::CString;
use std::time::{Duration, Instant};

macro_rules! hb {
    ($($a:tt)*) => {
        emit("sup", &format!("[hostboot] {}", format!($($a)*)))
    };
}

// Fixed guest fd numbers for the handover (spec 3.4):
// the spawn child dup2s the property workspace fd and
// the service socket fd onto these before exec, and
// the env strings are built with the same numbers
// before fork, so the child never formats a string.
pub const PROP_FD: i32 = 10;
pub const SOCK_FD: i32 = 11;

pub const RESTART_CAP: u32 = 20;
pub const RESTART_FLOOR: Duration = Duration::from_secs(5);
pub const STOP_GRACE: Duration = Duration::from_secs(2);

/// One hardcoded service (spec 3.2, transcribed from
/// gbInitRc). vgid for media is system (1000): init
/// semantics are gid=first group entry, the rest are
/// supplementary groups vcreds does not track.
pub struct SvcDef {
    pub name: &'static str,
    pub argv: &'static [&'static str],
    pub vuid: u32,
    pub vgid: u32,
    /// (socket name, mode, owner uid, owner gid)
    pub socket: Option<(&'static str, u32, u32, u32)>,
    pub oneshot: bool,
    pub ioprio: Option<&'static str>,
}

pub const SERVICES: [SvcDef; 10] = [
    SvcDef { name: "servicemanager",
        argv: &["/system/bin/servicemanager"],
        vuid: 0, vgid: 0, socket: None,
        oneshot: false, ioprio: None },
    SvcDef { name: "vold",
        argv: &["/system/bin/vold"],
        vuid: 0, vgid: 0,
        socket: Some(("vold", 0o660, 0, 1009)),
        oneshot: false, ioprio: Some("be 2") },
    SvcDef { name: "netd",
        argv: &["/system/bin/netd"],
        vuid: 0, vgid: 0,
        socket: Some(("netd", 0o660, 0, 1000)),
        oneshot: false, ioprio: None },
    SvcDef { name: "installd",
        argv: &["/system/bin/installd"],
        vuid: 0, vgid: 0,
        socket: Some(("installd", 0o600, 1000, 1000)),
        oneshot: false, ioprio: None },
    SvcDef { name: "media",
        argv: &["/system/bin/mediaserver"],
        vuid: 1013, vgid: 1000, socket: None,
        oneshot: false, ioprio: Some("rt 4") },
    SvcDef { name: "surfaceflinger",
        argv: &["/system/bin/surfaceflinger"],
        vuid: 0, vgid: 0, socket: None,
        oneshot: false, ioprio: None },
    SvcDef { name: "zygote",
        argv: &["/system/bin/app_process", "-Xzygote",
            "/system/bin", "--zygote",
            "--start-system-server"],
        vuid: 0, vgid: 0,
        socket: Some(("zygote", 0o666, 0, 0)),
        oneshot: false, ioprio: None },
    SvcDef { name: "bootanimation",
        argv: &["/bin/sh", "/bootanim.sh"],
        vuid: 1003, vgid: 1003, socket: None,
        oneshot: false, ioprio: None },
    SvcDef { name: "gbprobe",
        argv: &["/system/bin/gbprobe", "gprobe", "r1"],
        vuid: 1003, vgid: 1003, socket: None,
        oneshot: true, ioprio: None },
    SvcDef { name: "paxprobe",
        argv: &["/bin/sh", "/probe.sh"],
        vuid: 0, vgid: 0, socket: None,
        oneshot: true, ioprio: None },
];

/// Env mother table (spec 3.4, gbInitRc exports).
pub const ENV_MOTHER: [&str; 5] = [
    "PATH=/sbin:/bin:/system/bin",
    "ANDROID_ROOT=/system",
    "ANDROID_DATA=/data",
    "LD_LIBRARY_PATH=/system/lib",
    "BOOTCLASSPATH=/system/framework/core.jar:\
/system/framework/bouncycastle.jar:\
/system/framework/ext.jar:\
/system/framework/framework.jar:\
/system/framework/android.policy.jar:\
/system/framework/services.jar:\
/system/framework/core-junit.jar",
];

/// The 18 OOM adj/mem properties (spec says 17; rc has 18) of rc `on boot`,
/// in rc order (gbInitRc:223-239).
pub const OOM_PROPS: [(&str, &str); 18] = [
    ("ro.FOREGROUND_APP_ADJ", "0"),
    ("ro.VISIBLE_APP_ADJ", "1"),
    ("ro.PERCEPTIBLE_APP_ADJ", "2"),
    ("ro.HEAVY_WEIGHT_APP_ADJ", "3"),
    ("ro.SECONDARY_SERVER_ADJ", "4"),
    ("ro.BACKUP_APP_ADJ", "5"),
    ("ro.HOME_APP_ADJ", "6"),
    ("ro.HIDDEN_APP_MIN_ADJ", "7"),
    ("ro.EMPTY_APP_ADJ", "15"),
    ("ro.FOREGROUND_APP_MEM", "2048"),
    ("ro.VISIBLE_APP_MEM", "3072"),
    ("ro.PERCEPTIBLE_APP_MEM", "4096"),
    ("ro.HEAVY_WEIGHT_APP_MEM", "4096"),
    ("ro.SECONDARY_SERVER_MEM", "6144"),
    ("ro.BACKUP_APP_MEM", "6144"),
    ("ro.HOME_APP_MEM", "6144"),
    ("ro.HIDDEN_APP_MEM", "7168"),
    ("ro.EMPTY_APP_MEM", "8192"),
];

// ---- property area (spec 5.1) ----
// Layout per bionic237 _system_properties.h and
// property_service.c: 8 header words + 247 toc words
// = 1020 bytes, prop_infos (128B each) from 1024.
// All functions here work on a byte slice so the
// host tests can drive them without a guest; the
// HostBoot wrapper owns the shared mmap and the
// futex wakes the pure layer cannot do.

pub const PROP_NAME_MAX: usize = 32;
pub const PROP_VALUE_MAX: usize = 92;
pub const PA_SIZE: usize = 32768;
pub const PA_COUNT_MAX: usize = 247;
pub const PA_INFO_START: usize = 1024;
const PA_MAGIC: u32 = 0x504f_5250;
const PA_VERSION: u32 = 0x4543_4f76;

fn rd_u32(area: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(area[off..off + 4].try_into().unwrap())
}

fn wr_u32(area: &mut [u8], off: usize, v: u32) {
    // Volatile: guest readers mmap the same pages and
    // poll serial; the publish order (value bytes,
    // then serial) must not be reordered away.
    unsafe {
        std::ptr::write_volatile(
            area.as_mut_ptr().add(off) as *mut u32,
            v,
        );
    }
}

pub fn prop_area_init(area: &mut [u8]) {
    for b in area.iter_mut() {
        *b = 0;
    }
    wr_u32(area, 8, PA_MAGIC);
    wr_u32(area, 12, PA_VERSION);
}

pub fn prop_count(area: &[u8]) -> usize {
    rd_u32(area, 0) as usize
}

/// Find a property's info offset, linear toc scan
/// exactly as __system_property_find does.
pub fn prop_find(area: &[u8], name: &str) -> Option<usize> {
    let count = prop_count(area).min(PA_COUNT_MAX);
    for i in 0..count {
        let toc = rd_u32(area, 32 + i * 4);
        let namelen = (toc >> 24) as usize;
        if namelen != name.len() {
            continue;
        }
        let off = (toc & 0x00ff_ffff) as usize;
        if off + 128 > area.len() {
            continue;
        }
        if &area[off..off + namelen] == name.as_bytes() {
            return Some(off);
        }
    }
    None
}

#[allow(dead_code)] // segment 2 reads
pub fn prop_get<'a>(area: &'a [u8], name: &str) -> Option<&'a str> {
    let off = prop_find(area, name)?;
    let serial = rd_u32(area, off + 32);
    let len = (serial >> 24) as usize;
    if len >= PROP_VALUE_MAX || off + 36 + len > area.len() {
        return None;
    }
    std::str::from_utf8(&area[off + 36..off + 36 + len]).ok()
}

/// Outcome of one area write: whether it applied,
/// and the prop_info serial offset the wrapper must
/// futex-wake (the area serial at offset 4 is woken
/// on every applied write, as property_set does).
pub struct PropOutcome {
    pub applied: bool,
    pub pi_serial_off: Option<usize>,
}

/// property_set's area half (ps.c:285-324): ro.*
/// once set never changes, new names append at
/// count, updates follow update_prop_info's serial
/// dance. net.change / persist.* side effects live
/// in the wrapper, which recurses like the C does.
pub fn prop_set_area(
    area: &mut [u8],
    name: &str,
    value: &str,
) -> PropOutcome {
    let no = PropOutcome { applied: false, pi_serial_off: None };
    if name.is_empty()
        || name.len() >= PROP_NAME_MAX
        || value.len() >= PROP_VALUE_MAX
    {
        return no;
    }
    if let Some(off) = prop_find(area, name) {
        if name.starts_with("ro.") {
            return no;
        }
        let serial = rd_u32(area, off + 32);
        wr_u32(area, off + 32, serial | 1);
        area[off + 36..off + 36 + value.len()]
            .copy_from_slice(value.as_bytes());
        area[off + 36 + value.len()] = 0;
        std::sync::atomic::compiler_fence(
            std::sync::atomic::Ordering::SeqCst,
        );
        let serial = rd_u32(area, off + 32);
        wr_u32(
            area,
            off + 32,
            ((value.len() as u32) << 24)
                | ((serial + 1) & 0x00ff_ffff),
        );
        let pa_serial = rd_u32(area, 4);
        wr_u32(area, 4, pa_serial.wrapping_add(1));
        return PropOutcome {
            applied: true,
            pi_serial_off: Some(off + 32),
        };
    }
    let count = prop_count(area);
    if count >= PA_COUNT_MAX {
        return no;
    }
    let off = PA_INFO_START + count * 128;
    wr_u32(area, off + 32, (value.len() as u32) << 24);
    area[off..off + name.len()].copy_from_slice(name.as_bytes());
    area[off + name.len()] = 0;
    area[off + 36..off + 36 + value.len()]
        .copy_from_slice(value.as_bytes());
    area[off + 36 + value.len()] = 0;
    std::sync::atomic::compiler_fence(
        std::sync::atomic::Ordering::SeqCst,
    );
    wr_u32(
        area,
        32 + count * 4,
        ((name.len() as u32) << 24) | off as u32,
    );
    wr_u32(area, 0, (count + 1) as u32);
    let pa_serial = rd_u32(area, 4);
    wr_u32(area, 4, pa_serial.wrapping_add(1));
    PropOutcome { applied: true, pi_serial_off: Some(off + 32) }
}

/// load_properties' parse half (ps.c:424-449):
/// key=value lines, whitespace trimmed both sides,
/// # comments, lines without '=' skipped. The
/// caller applies pairs through the wrapper's
/// set_prop so net.change recursion matches init.
pub fn parse_prop_text(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for line in text.split('\n') {
        let Some(eq) = line.find('=') else { continue };
        let key = line[..eq].trim();
        if key.starts_with('#') {
            continue;
        }
        let value = line[eq + 1..].trim();
        out.push((key.to_string(), value.to_string()));
    }
    out
}

/// set_init_properties (init.c:576-600) fed by
/// import_kernel_cmdline(0) (init.c:392-461): the
/// androidboot.* keys init harvests, in the exact
/// order init sets them. No qemu= on our cmdline,
/// so no ro.kernel.* is produced. ro.revision is
/// "0": hardware comes from the cmdline, so
/// get_hardware_name returns before touching the
/// revision global (util.c:416-424).
pub fn init_props_from_cmdline(
    cmdline: &str,
) -> Vec<(String, String)> {
    let get = |key: &str| -> String {
        for tok in cmdline.split_whitespace() {
            if let Some(v) = tok.strip_prefix(key) {
                if let Some(v) = v.strip_prefix('=') {
                    return v.to_string();
                }
            }
        }
        String::new()
    };
    let bootmode = get("androidboot.mode");
    let factorytest = match bootmode.as_str() {
        "factory" => "1",
        "factory2" => "2",
        _ => "0",
    };
    let or_unknown = |s: String| {
        if s.is_empty() { "unknown".to_string() } else { s }
    };
    vec![
        ("ro.factorytest".into(), factorytest.into()),
        ("ro.serialno".into(), get("androidboot.serialno")),
        ("ro.bootmode".into(), or_unknown(bootmode)),
        ("ro.baseband".into(),
            or_unknown(get("androidboot.baseband"))),
        ("ro.carrier".into(),
            or_unknown(get("androidboot.carrier"))),
        ("ro.bootloader".into(),
            or_unknown(get("androidboot.bootloader"))),
        ("ro.hardware".into(), get("androidboot.hardware")),
        ("ro.revision".into(), "0".into()),
    ]
}

/// Env for one service spawn (spec 3.4): mother
/// table + workspace handover + socket handover.
pub fn service_env(def: &SvcDef) -> Vec<String> {
    let mut env: Vec<String> =
        ENV_MOTHER.iter().map(|s| s.to_string()).collect();
    env.push(format!(
        "ANDROID_PROPERTY_WORKSPACE={PROP_FD},{PA_SIZE}"
    ));
    if let Some((name, _, _, _)) = def.socket {
        env.push(format!("ANDROID_SOCKET_{name}={SOCK_FD}"));
    }
    env
}

// ---- property socket service (spec 5.3) ----
// Tables and checks transcribed from GB
// property_service.c (ps.c:60-102, 202-245) with
// AID values from android_filesystem_config.h.

pub const AID_SYSTEM: u32 = 1000;
pub const AID_RADIO: u32 = 1001;
pub const AID_LOG: u32 = 1007;
pub const AID_DHCP: u32 = 1014;
pub const AID_VPN: u32 = 1016;
pub const AID_SHELL: u32 = 2000;

/// property_perms (ps.c:60-86), whole table.
pub const PROPERTY_PERMS: [(&str, u32, u32); 24] = [
    ("net.rmnet0.", AID_RADIO, 0),
    ("net.gprs.", AID_RADIO, 0),
    ("net.ppp", AID_RADIO, 0),
    ("ril.", AID_RADIO, 0),
    ("gsm.", AID_RADIO, 0),
    ("persist.radio", AID_RADIO, 0),
    ("net.dns", AID_RADIO, 0),
    ("net.", AID_SYSTEM, 0),
    ("dev.", AID_SYSTEM, 0),
    ("runtime.", AID_SYSTEM, 0),
    ("hw.", AID_SYSTEM, 0),
    ("sys.", AID_SYSTEM, 0),
    ("service.", AID_SYSTEM, 0),
    ("wlan.", AID_SYSTEM, 0),
    ("dhcp.", AID_SYSTEM, 0),
    ("dhcp.", AID_DHCP, 0),
    ("vpn.", AID_SYSTEM, 0),
    ("vpn.", AID_VPN, 0),
    ("debug.", AID_SHELL, 0),
    ("log.", AID_SHELL, 0),
    ("service.adb.root", AID_SHELL, 0),
    ("persist.sys.", AID_SYSTEM, 0),
    ("persist.service.", AID_SYSTEM, 0),
    ("persist.security.", AID_SYSTEM, 0),
];

/// check_perms (ps.c:225-245): root always; the
/// ro. prefix is stripped before the table scan;
/// a row matches on uid or gid (zero never does).
pub fn check_perms(name: &str, uid: u32, gid: u32) -> bool {
    if uid == 0 {
        return true;
    }
    let name = name.strip_prefix("ro.").unwrap_or(name);
    PROPERTY_PERMS.iter().any(|(prefix, puid, pgid)| {
        name.starts_with(prefix)
            && ((uid != 0 && *puid == uid)
                || (gid != 0 && *pgid == gid))
    })
}

/// check_control_perms (ps.c:202-220): system/root
/// always; otherwise only dumpstate for shell/log.
pub fn check_control_perms(
    svc: &str,
    uid: u32,
    gid: u32,
) -> bool {
    if uid == AID_SYSTEM || uid == 0 {
        return true;
    }
    svc == "dumpstate"
        && ((uid != 0 && uid == AID_SHELL)
            || (gid != 0 && gid == AID_LOG))
}

/// ctl.* service-name aliases. The GB framework
/// addresses the boot animation service as
/// "bootanim" (the stock init.rc name), while
/// our table -- inherited from gbInitRc -- calls
/// it "bootanimation"; segment 2's field log
/// showed ctl.start bootanim hitting unknown
/// service twice and the animation never
/// exiting. Resolve the alias at the ctl seat
/// only: the table name and init.svc.* stay
/// "bootanimation" so the gold-standard table
/// comparison does not move. Unknown names pass
/// through and still hit unknown service.
pub fn resolve_service_alias(name: &str) -> &str {
    match name {
        "bootanim" => "bootanimation",
        other => other,
    }
}

/// One prop_msg (ps.c:360-422): cmd u32 LE,
/// name[32], value[92]; cmd 1 = PROP_MSG_SETPROP.
/// name/value tails are force-NULed exactly as
/// handle_property_set_fd does before use.
pub fn parse_prop_msg(
    buf: &[u8; 128],
) -> Option<(String, String)> {
    let cmd = u32::from_le_bytes(buf[0..4].try_into().unwrap());
    if cmd != 1 {
        return None;
    }
    let field = |bytes: &[u8]| -> String {
        let mut b = bytes.to_vec();
        if let Some(last) = b.last_mut() {
            *last = 0;
        }
        let end = b.iter().position(|c| *c == 0).unwrap_or(b.len());
        String::from_utf8_lossy(&b[..end]).into_owned()
    };
    Some((field(&buf[4..36]), field(&buf[36..128])))
}

// ---- service state machine (spec 3.5) ----

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum SvcState {
    Running { pid: i32, started: Instant },
    RestartWait { at: Instant },
    Stopping { pid: i32, kill_at: Instant },
    Stopped,
}

pub struct SvcRt {
    pub state: SvcState,
    pub restarts: u32,
    pub manual_stop: bool,
    /// ctl.restart on a running service: stop it,
    /// then spawn again from the exit seat instead
    /// of settling Stopped.
    pub pending_restart: bool,
    pub last_exit: String,
}

impl SvcRt {
    fn new() -> Self {
        SvcRt {
            state: SvcState::Stopped,
            restarts: 0,
            manual_stop: false,
            pending_restart: false,
            last_exit: String::new(),
        }
    }
    pub fn pid(&self) -> Option<i32> {
        match self.state {
            SvcState::Running { pid, .. } => Some(pid),
            SvcState::Stopping { pid, .. } => Some(pid),
            _ => None,
        }
    }
}

/// Pure restart decision (init.c restart floor of
/// started+5s, spec 3.5 cap): given the facts at an
/// exit, where does the service go next?
#[derive(PartialEq, Debug)]
pub enum ExitDecision {
    Stopped,
    RestartAt(Instant),
    FatalCap,
}

pub fn exit_decision(
    oneshot: bool,
    manual_stop: bool,
    restarts_done: u32,
    started: Instant,
) -> ExitDecision {
    if oneshot || manual_stop {
        return ExitDecision::Stopped;
    }
    if restarts_done >= RESTART_CAP {
        return ExitDecision::FatalCap;
    }
    ExitDecision::RestartAt(started + RESTART_FLOOR)
}

pub struct HostBoot {
    rootfs: String,
    /// Shared property area mapping (MAP_SHARED on
    /// {rootfs}/dev/__properties__, node retained
    /// per spec 5.4 default). Null until boot()
    /// builds it; the mapping lives for the session.
    area: *mut u8,
    /// O_RDONLY workspace fd kept for spawn dup2.
    area_ro_fd: i32,
    persist_loaded: bool,
    svcs: Vec<SvcRt>,
    /// Spawned pids whose launch exec has not yet
    /// completed: their ProcState still says native
    /// (they forked from W0's image) and flips to
    /// compat at the exec event, like the guest
    /// root's launch flip in init mode.
    pending_launch: HashSet<i32>,
    /// property_service listener (spec 5.3), -1
    /// until start_property_service binds it.
    prop_listen_fd: i32,
    /// Accepted property clients mid-message:
    /// nonblocking fds with partial 128B buffers,
    /// serviced from the tracer loop head so a
    /// client that connects and stalls cannot
    /// stall W0 the way init's blocking recv
    /// could stall init.
    prop_clients: Vec<PropClient>,
}

/// One accepted property_service connection.
pub struct PropClient {
    fd: i32,
    buf: Vec<u8>,
    pid: i32,
    ruid: u32,
    rgid: u32,
    born: Instant,
}

impl HostBoot {
    pub fn new(rootfs: &str) -> Self {
        HostBoot {
            rootfs: rootfs.to_string(),
            area: std::ptr::null_mut(),
            area_ro_fd: -1,
            persist_loaded: false,
            svcs: SERVICES.iter().map(|_| SvcRt::new()).collect(),
            pending_launch: HashSet::new(),
            prop_listen_fd: -1,
            prop_clients: Vec::new(),
        }
    }

    fn area_slice(&mut self) -> &mut [u8] {
        unsafe { std::slice::from_raw_parts_mut(self.area, PA_SIZE) }
    }

    fn futex_wake(&self, off: usize) {
        // FUTEX_WAKE on the serial word, as ps.c's
        // __futex_wake after every applied write.
        unsafe {
            libc::syscall(
                libc::SYS_futex,
                self.area.add(off) as *mut libc::c_void,
                1i32, // FUTEX_WAKE
                i32::MAX,
                std::ptr::null_mut::<libc::c_void>(),
                std::ptr::null_mut::<libc::c_void>(),
                0i32,
            );
        }
    }

    /// property_set with its side effects (ps.c:
    /// 324-346): net.* updates net.change, persist.*
    /// writes through to /data/property once the
    /// persistent set has been loaded.
    pub fn set_prop(&mut self, name: &str, value: &str) -> bool {
        let out = prop_set_area(self.area_slice(), name, value);
        if !out.applied {
            return false;
        }
        if let Some(off) = out.pi_serial_off {
            self.futex_wake(off);
        }
        self.futex_wake(4);
        if name.starts_with("net.") {
            if name != "net.change" {
                self.set_prop("net.change", name);
            }
        } else if self.persist_loaded
            && name.starts_with("persist.")
        {
            self.write_persistent(name, value);
        }
        // The one property trigger (spec 5.4): the
        // rc `on property:service.bootanim.exit=1`
        // stop, checked on every applied write --
        // socket and host-internal alike, as init's
        // property_changed tail does. stop_service
        // on a not-yet-started bootanimation (static
        // load time) is a logged no-op.
        if name == "service.bootanim.exit" && value == "1" {
            hb!("trigger service.bootanim.exit=1: \
stopping bootanimation");
            self.stop_service("bootanimation");
        }
        true
    }

    fn write_persistent(&self, name: &str, value: &str) {
        let dir = format!("{}/data/property", self.rootfs);
        let tmp = format!("{dir}/.temp");
        let path = format!("{dir}/{name}");
        if std::fs::write(&tmp, value).is_ok() {
            let _ = std::fs::rename(&tmp, &path);
        }
    }

    /// notify_service_state (init.c:75-83).
    fn notify_svc(&mut self, name: &str, state: &str) {
        if name.len() + 10 > PROP_NAME_MAX {
            return;
        }
        self.set_prop(&format!("init.svc.{name}"), state);
    }
}

impl HostBoot {
    /// Build the workspace (init_workspace shape,
    /// ps.c:107-145) minus the unlink: spec 5.4
    /// keeps the node for gold-standard comparison.
    fn build_area(&mut self) -> bool {
        let path = format!("{}/dev/__properties__", self.rootfs);
        let cpath = CString::new(path.clone()).unwrap();
        unsafe {
            let fd = libc::open(
                cpath.as_ptr(),
                libc::O_RDWR | libc::O_CREAT,
                0o600,
            );
            if fd < 0 {
                hb!("property area open {path} failed errno={}",
                    errno());
                return false;
            }
            if libc::ftruncate(fd, PA_SIZE as libc::off_t) < 0 {
                hb!("property area ftruncate failed errno={}",
                    errno());
                libc::close(fd);
                return false;
            }
            let data = libc::mmap(
                std::ptr::null_mut(),
                PA_SIZE,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_SHARED,
                fd,
                0,
            );
            libc::close(fd);
            if data == libc::MAP_FAILED {
                hb!("property area mmap failed errno={}", errno());
                return false;
            }
            self.area = data as *mut u8;
            let ro = libc::open(cpath.as_ptr(), libc::O_RDONLY);
            if ro < 0 {
                hb!("property area ro open failed errno={}",
                    errno());
                return false;
            }
            self.area_ro_fd = ro;
        }
        prop_area_init(self.area_slice());
        true
    }

    /// Load one property file if present (spec 5.2:
    /// missing files are skipped, never created).
    fn load_prop_file(&mut self, guest_path: &str) {
        let host = format!("{}{}", self.rootfs, guest_path);
        match std::fs::read_to_string(&host) {
            Ok(text) => {
                let pairs = parse_prop_text(&text);
                let (mut applied, mut rejected) = (0, 0);
                for (k, v) in &pairs {
                    if self.set_prop(k, v) {
                        applied += 1;
                    } else {
                        rejected += 1;
                    }
                }
                hb!("prop file {guest_path}: {applied} applied, \
{rejected} rejected (ro.* first-write-wins)");
            }
            Err(_) => {
                hb!("prop file {guest_path}: absent, skipped");
            }
        }
    }

    /// load_persistent_properties (ps.c:464-502):
    /// /data/property/persist.* files, value is the
    /// raw file content. Sorted for a reproducible
    /// toc order (init's readdir order is whatever
    /// the filesystem hands back; logical content
    /// is the same either way).
    fn load_persistent(&mut self) {
        let dir = format!("{}/data/property", self.rootfs);
        let mut names: Vec<String> = Vec::new();
        if let Ok(rd) = std::fs::read_dir(&dir) {
            for e in rd.flatten() {
                let n = e.file_name().to_string_lossy().into_owned();
                if n.starts_with("persist.")
                    && e.file_type().map(|t| t.is_file())
                        .unwrap_or(false)
                {
                    names.push(n);
                }
            }
        }
        names.sort();
        let mut applied = 0;
        for n in &names {
            if let Ok(v) =
                std::fs::read_to_string(format!("{dir}/{n}"))
            {
                let v = &v[..v.len().min(PROP_VALUE_MAX - 1)];
                if self.set_prop(n, v) {
                    applied += 1;
                }
            }
        }
        hb!("persist props: {applied} applied from {dir}");
        self.persist_loaded = true;
    }
}

impl HostBoot {
    /// The boot sequence (spec 3.3, property order
    /// per 5.2 which follows init.c's action queue:
    /// early-init, property_init, set_init_properties,
    /// on init, on fs, start_property_service's loads,
    /// on boot). Spawns the ten services last, in
    /// table order.
    pub fn boot(
        &mut self,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        hb!("mode=host-boot segment2: init binary retired, \
host orchestrates {} services", SERVICES.len());
        // early-init: evidence parity file.
        let _ = std::fs::write(
            format!("{}/probe-early-init.txt", self.rootfs),
            "ok",
        );
        hb!("early-init: wrote /probe-early-init.txt");
        // on init: /data skeleton.
        for (d, mode) in [
            ("data/misc", None),
            ("data/dalvik-cache", Some(0o771)),
            ("data/system", None),
            ("data/data", None),
            ("data/app", None),
            ("data/local", None),
            ("data/anr", Some(0o771)),
            ("dev/socket", Some(0o755)),
        ] {
            let p = format!("{}/{}", self.rootfs, d);
            let _ = std::fs::create_dir_all(&p);
            if let Some(m) = mode {
                if let Ok(c) = CString::new(p) {
                    unsafe { libc::chmod(c.as_ptr(), m) };
                }
            }
        }
        hb!("init: /data skeleton + /dev/socket ready");
        // Property area + static load (spec 5.2).
        if !self.build_area() {
            hb!("FATAL: property area build failed; \
services will start without a workspace");
        } else {
            self.load_prop_file("/default.prop");
            let cmdline = std::fs::read_to_string(
                format!("{}/proc/cmdline", self.rootfs),
            )
            .unwrap_or_default();
            for (k, v) in init_props_from_cmdline(&cmdline) {
                self.set_prop(&k, &v);
            }
            hb!("set_init_properties done (cmdline: {})",
                cmdline.trim());
            self.set_prop("pax.stage", "init");
            self.set_prop("pax.stage", "fs");
            self.load_prop_file("/system/build.prop");
            self.load_prop_file("/system/default.prop");
            self.load_prop_file("/data/local.prop");
            self.load_persistent();
            // start_property_service's tail
            // (ps.c:525-533): the socket opens after
            // the loads, before rc `on boot` runs.
            self.start_property_service();
            for (k, v) in OOM_PROPS {
                self.set_prop(k, v);
            }
            self.set_prop("pax.stage", "boot");
            hb!("property load complete: count={}",
                prop_count(self.area_slice()));
        }
        // on boot: start the ten, table order.
        for idx in 0..SERVICES.len() {
            if let Some(io) = SERVICES[idx].ioprio {
                hb!("{}: ioprio {io} skipped (host does not \
set it; supervisor faked it in init mode)",
                    SERVICES[idx].name);
            }
            self.spawn_service(idx, procs, vcreds, coord);
        }
        hb!("boot sequence complete");
    }
}

impl HostBoot {
    /// start_property_service's socket half
    /// (ps.c:525-533, spec 5.3): stream, 0666,
    /// backlog 8, nonblocking listener serviced
    /// from the tracer loop head.
    fn start_property_service(&mut self) {
        let path = format!(
            "{}/dev/socket/property_service",
            self.rootfs
        );
        unsafe {
            let fd = libc::socket(
                libc::AF_UNIX,
                libc::SOCK_STREAM
                    | libc::SOCK_CLOEXEC
                    | libc::SOCK_NONBLOCK,
                0,
            );
            if fd < 0 {
                hb!("property_service socket() failed \
errno={}", errno());
                return;
            }
            let cpath = CString::new(path.clone()).unwrap();
            libc::unlink(cpath.as_ptr());
            let mut addr: libc::sockaddr_un =
                std::mem::zeroed();
            addr.sun_family =
                libc::AF_UNIX as libc::sa_family_t;
            let bytes = path.as_bytes();
            if bytes.len() >= addr.sun_path.len() {
                hb!("property_service path too long");
                libc::close(fd);
                return;
            }
            for (i, b) in bytes.iter().enumerate() {
                addr.sun_path[i] = *b as libc::c_char;
            }
            let len = (std::mem::offset_of!(
                libc::sockaddr_un, sun_path
            ) + bytes.len()) as libc::socklen_t;
            if libc::bind(
                fd,
                &addr as *const libc::sockaddr_un
                    as *const libc::sockaddr,
                len,
            ) != 0
            {
                hb!("property_service bind {path} failed \
errno={}", errno());
                libc::close(fd);
                return;
            }
            libc::chmod(cpath.as_ptr(), 0o666);
            if libc::listen(fd, 8) != 0 {
                hb!("property_service listen failed \
errno={}", errno());
                libc::close(fd);
                return;
            }
            self.prop_listen_fd = fd;
            hb!("property_service listening \
/dev/socket/property_service mode=666 backlog=8");
        }
    }

    /// Service the property listener: accept what
    /// is pending, read what each client has sent,
    /// handle complete 128B messages. Called from
    /// the tracer loop head and the deadline tick;
    /// the loop's poll is capped while host-boot
    /// runs so an idle guest still gets its
    /// setprop answered within ~100ms.
    pub fn service_props(
        &mut self,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        if self.prop_listen_fd < 0 {
            return;
        }
        loop {
            let fd = unsafe {
                libc::accept4(
                    self.prop_listen_fd,
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    libc::SOCK_CLOEXEC | libc::SOCK_NONBLOCK,
                )
            };
            if fd < 0 {
                break;
            }
            // SO_PEERCRED at accept, as init does;
            // the kernel reports the app uid for
            // every guest process, so identity is
            // resolved through vcreds at handle time.
            let mut cr: libc::ucred = unsafe { std::mem::zeroed() };
            let mut cr_len =
                std::mem::size_of::<libc::ucred>() as libc::socklen_t;
            let rc = unsafe {
                libc::getsockopt(
                    fd,
                    libc::SOL_SOCKET,
                    libc::SO_PEERCRED,
                    &mut cr as *mut libc::ucred
                        as *mut libc::c_void,
                    &mut cr_len,
                )
            };
            if rc != 0 {
                hb!("sys_prop: SO_PEERCRED failed \
errno={}; dropping client", errno());
                unsafe { libc::close(fd) };
                continue;
            }
            if self.prop_clients.len() >= 16 {
                hb!("sys_prop: too many clients; \
dropping pid={}", cr.pid);
                unsafe { libc::close(fd) };
                continue;
            }
            self.prop_clients.push(PropClient {
                fd,
                buf: Vec::new(),
                pid: cr.pid,
                ruid: cr.uid,
                rgid: cr.gid,
                born: Instant::now(),
            });
        }
        let mut done: Vec<usize> = Vec::new();
        for (i, c) in self.prop_clients.iter_mut().enumerate() {
            let mut chunk = [0u8; 128];
            loop {
                let want = 128 - c.buf.len();
                if want == 0 {
                    break;
                }
                let n = unsafe {
                    libc::read(
                        c.fd,
                        chunk.as_mut_ptr() as *mut libc::c_void,
                        want.min(chunk.len()),
                    )
                };
                if n > 0 {
                    c.buf.extend_from_slice(&chunk[..n as usize]);
                } else if n == 0 {
                    // EOF: complete or mismatch.
                    done.push(i);
                    break;
                } else if errno() == libc::EAGAIN {
                    break;
                } else {
                    done.push(i);
                    break;
                }
            }
            if c.buf.len() >= 128 {
                done.push(i);
            } else if c.born.elapsed() > Duration::from_secs(5) {
                hb!("sys_prop: client pid={} stalled \
at {}B; dropping", c.pid, c.buf.len());
                done.push(i);
            }
        }
        done.sort_unstable();
        done.dedup();
        for i in done.into_iter().rev() {
            let c = self.prop_clients.remove(i);
            unsafe { libc::close(c.fd) };
            if c.buf.len() == 128 {
                let mut msg = [0u8; 128];
                msg.copy_from_slice(&c.buf);
                self.handle_prop_msg(
                    &msg, c.pid, c.ruid, c.rgid,
                    procs, vcreds, coord,
                );
            } else if !c.buf.is_empty() {
                hb!("sys_prop: mis-match msg size \
received: {} expected: 128 (pid={})",
                    c.buf.len(), c.pid);
            }
        }
    }
}

impl HostBoot {
    /// handle_property_set_fd's dispatch
    /// (ps.c:383-422): ctl.* to the control gate,
    /// everything else to check_perms. Peer
    /// identity: vcreds book first, coordinator's
    /// global book second, then the existing
    /// unknown-peer rule (patch_peercred's: a peer
    /// under our own host uid speaks as (0,0)),
    /// logged; a peer outside the guest uid is
    /// not a guest at all and is refused.
    fn handle_prop_msg(
        &mut self,
        msg: &[u8; 128],
        pid: i32,
        ruid: u32,
        rgid: u32,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        let Some((name, value)) = parse_prop_msg(msg) else {
            hb!("sys_prop: unknown cmd from pid={pid}");
            return;
        };
        let (vu, vg) = match vcreds.get(&pid) {
            Some(c) => *c,
            None => match coord.vcred_query(pid) {
                Some(c) => c,
                None => {
                    if ruid != unsafe { libc::getuid() } as u32 {
                        hb!("sys_prop: peer pid={pid} \
ruid={ruid} is not a guest; refusing \
name={name}");
                        return;
                    }
                    hb!("sys_prop: peer pid={pid} not in \
vcreds book; unknown-peer rule (0,0) \
name={name}");
                    (0, 0)
                }
            },
        };
        let _ = rgid;
        if let Some(ctl) = name.strip_prefix("ctl.") {
            if check_control_perms(&value, vu, vg) {
                self.handle_control(
                    ctl, &value, procs, vcreds, coord,
                );
            } else {
                hb!("sys_prop: Unable to {ctl} service \
ctl [{value}] vuid={vu} pid={pid}");
            }
            return;
        }
        if check_perms(&name, vu, vg) {
            let applied = self.set_prop(&name, &value);
            hb!("sys_prop: set {name}={value} \
vuid={vu} pid={pid} applied={applied}");
        } else {
            hb!("sys_prop: permission denied \
vuid={vu} name={name}");
        }
    }

    /// handle_control_message (init.c): GB init
    /// knows start/stop; restart is the spec's
    /// addition (5.3), routed to the launcher.
    /// Unknown service names log and do nothing.
    fn handle_control(
        &mut self,
        ctl: &str,
        svc: &str,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        hb!("ctl.{ctl} {svc}");
        let resolved = resolve_service_alias(svc);
        if resolved != svc {
            hb!("ctl.{ctl} {svc} -> {resolved} (alias)");
        }
        let svc = resolved;
        match ctl {
            "start" => {
                self.start_service(svc, procs, vcreds, coord)
            }
            "stop" => self.stop_service(svc),
            "restart" => {
                self.restart_service(svc, procs, vcreds, coord)
            }
            _ => hb!("unknown control msg '{ctl}'"),
        }
    }

    /// ctl.start / msg_start: spawn unless already
    /// running; a pending restart fires now.
    pub fn start_service(
        &mut self,
        name: &str,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        let Some(idx) =
            SERVICES.iter().position(|d| d.name == name)
        else {
            hb!("start {name}: unknown service");
            return;
        };
        match self.svcs[idx].state {
            SvcState::Running { pid, .. } => {
                hb!("start {name}: already running pid={pid}");
            }
            SvcState::Stopping { pid, .. } => {
                hb!("start {name}: stopping pid={pid}; \
will restart on exit");
                self.svcs[idx].pending_restart = true;
            }
            _ => {
                self.svcs[idx].restarts = 0;
                self.svcs[idx].pending_restart = false;
                self.spawn_service(idx, procs, vcreds, coord);
            }
        }
    }

    /// ctl.restart: running services stop and
    /// respawn from the exit seat; stopped ones
    /// simply start.
    pub fn restart_service(
        &mut self,
        name: &str,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        let Some(idx) =
            SERVICES.iter().position(|d| d.name == name)
        else {
            hb!("restart {name}: unknown service");
            return;
        };
        match self.svcs[idx].state {
            SvcState::Running { .. }
            | SvcState::Stopping { .. } => {
                self.stop_service(name);
                // After stop_service, which clears
                // any older pending restart.
                self.svcs[idx].pending_restart = true;
            }
            _ => {
                self.start_service(name, procs, vcreds, coord)
            }
        }
    }
}

impl HostBoot {
    /// create_socket semantics (util.c:120-155, spec
    /// 4): bind in {rootfs}/dev/socket, unlink stale
    /// node first, chmod the table mode, do NOT
    /// listen (the daemon listens). Owner is only
    /// bookkept: the app uid cannot chown to virtual
    /// ids, so guest-visible ownership is the app
    /// uid's, flagged unvalidated in spec 9.
    fn create_socket(&self, def: &SvcDef) -> Option<i32> {
        let (name, mode, uid, gid) = def.socket?;
        let path =
            format!("{}/dev/socket/{}", self.rootfs, name);
        unsafe {
            let fd = libc::socket(
                libc::AF_UNIX,
                libc::SOCK_STREAM | libc::SOCK_CLOEXEC,
                0,
            );
            if fd < 0 {
                hb!("{}: socket() failed errno={}",
                    def.name, errno());
                return None;
            }
            let cpath = CString::new(path.clone()).unwrap();
            libc::unlink(cpath.as_ptr());
            let mut addr: libc::sockaddr_un =
                std::mem::zeroed();
            addr.sun_family = libc::AF_UNIX as libc::sa_family_t;
            let bytes = path.as_bytes();
            if bytes.len() >= addr.sun_path.len() {
                hb!("{}: socket path too long", def.name);
                libc::close(fd);
                return None;
            }
            for (i, b) in bytes.iter().enumerate() {
                addr.sun_path[i] = *b as libc::c_char;
            }
            let len = (std::mem::offset_of!(
                libc::sockaddr_un, sun_path
            ) + bytes.len()) as libc::socklen_t;
            if libc::bind(
                fd,
                &addr as *const libc::sockaddr_un
                    as *const libc::sockaddr,
                len,
            ) != 0
            {
                hb!("{}: bind {path} failed errno={}",
                    def.name, errno());
                libc::close(fd);
                return None;
            }
            libc::chmod(cpath.as_ptr(), mode);
            hb!("{}: socket /dev/socket/{name} mode={mode:o} \
owner-book={uid}:{gid} (not listened)",
                def.name);
            Some(fd)
        }
    }

    fn unlink_socket(&self, def: &SvcDef) {
        if let Some((name, _, _, _)) = def.socket {
            let path =
                format!("{}/dev/socket/{}", self.rootfs, name);
            if let Ok(c) = CString::new(path) {
                unsafe { libc::unlink(c.as_ptr()) };
            }
        }
    }
}

impl HostBoot {
    /// Spawn one service instance (spec 3.4). All
    /// strings are built before fork; the child only
    /// makes async-signal-safe calls: setpgid, fd
    /// surgery onto the fixed handover numbers,
    /// signal disposition/mask reset, chdir,
    /// PTRACE_TRACEME, SIGSTOP, execve of the guest
    /// argv[0] -- which the tracer's entry_exec then
    /// rewrites to busybox/gbloader exactly as it
    /// does for init's children. The child's
    /// ProcState starts native (it forked from W0's
    /// image) and flips to compat at its exec event.
    fn spawn_service(
        &mut self,
        idx: usize,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) -> bool {
        let def = &SERVICES[idx];
        let sock_fd = self.create_socket(def);
        if def.socket.is_some() && sock_fd.is_none() {
            hb!("{}: socket pre-create failed; spawning \
without it (daemon will fail its own way)", def.name);
        }
        let argv_cs: Vec<CString> = def
            .argv
            .iter()
            .map(|a| CString::new(*a).unwrap())
            .collect();
        let mut child_argv: Vec<*const libc::c_char> =
            argv_cs.iter().map(|c| c.as_ptr()).collect();
        child_argv.push(std::ptr::null());
        let env_cs: Vec<CString> = service_env(def)
            .iter()
            .map(|e| CString::new(e.as_str()).unwrap())
            .collect();
        let mut child_envp: Vec<*const libc::c_char> =
            env_cs.iter().map(|c| c.as_ptr()).collect();
        child_envp.push(std::ptr::null());
        let prog = argv_cs[0].clone();
        let prop_fd = self.area_ro_fd;
        let devnull = unsafe {
            libc::open(
                b"/dev/null\0".as_ptr() as *const libc::c_char,
                libc::O_RDWR,
            )
        };
        let pid = unsafe { libc::fork() };
        if pid < 0 {
            hb!("{}: fork failed errno={}", def.name, errno());
            if let Some(s) = sock_fd {
                unsafe { libc::close(s) };
            }
            if devnull >= 0 {
                unsafe { libc::close(devnull) };
            }
            self.svcs[idx].state = SvcState::Stopped;
            self.notify_svc(def.name, "stopped");
            return false;
        }
        if pid == 0 {
            // ---- service child: async-signal-safe only
            unsafe {
                libc::setpgid(0, libc::getpid());
                // Park handover fds high, then land
                // them on the fixed numbers.
                let tmp_prop = if prop_fd >= 0 {
                    libc::fcntl(prop_fd, libc::F_DUPFD, 100)
                } else {
                    -1
                };
                let tmp_sock = match sock_fd {
                    Some(s) => libc::fcntl(s, libc::F_DUPFD, 100),
                    None => -1,
                };
                if devnull >= 0 {
                    libc::dup2(devnull, 0);
                    libc::dup2(devnull, 1);
                    libc::dup2(devnull, 2);
                }
                if tmp_prop >= 0 {
                    libc::dup2(tmp_prop, PROP_FD);
                }
                if tmp_sock >= 0 {
                    libc::dup2(tmp_sock, SOCK_FD);
                }
                // Close everything else: coordinator
                // socket, log fds, pipes must not leak
                // into the guest (init's children only
                // ever held workspace + socket fds).
                let mut fd = 3;
                while fd < 1024 {
                    if fd != PROP_FD && fd != SOCK_FD {
                        libc::close(fd);
                    }
                    fd += 1;
                }
                libc::signal(libc::SIGTERM, libc::SIG_DFL);
                libc::signal(libc::SIGCHLD, libc::SIG_DFL);
                libc::signal(libc::SIGUSR2, libc::SIG_DFL);
                let mut empty: libc::sigset_t =
                    std::mem::zeroed();
                libc::sigemptyset(&mut empty);
                libc::sigprocmask(
                    libc::SIG_SETMASK,
                    &empty,
                    std::ptr::null_mut(),
                );
                libc::chdir(b"/\0".as_ptr()
                    as *const libc::c_char);
                ptrace4(
                    PTRACE_TRACEME,
                    0,
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                );
                libc::raise(libc::SIGSTOP);
                libc::execve(
                    prog.as_ptr(),
                    child_argv.as_ptr(),
                    child_envp.as_ptr(),
                );
                libc::_exit(127);
            }
        }
        // ---- W0 parent ----
        if let Some(s) = sock_fd {
            unsafe { libc::close(s) };
        }
        if devnull >= 0 {
            unsafe { libc::close(devnull) };
        }
        let mut ps = ProcState::new("/", false, false);
        ps.parent = 0; // == root_pid in host-boot mode:
        // the handoff rule reads this as "direct child
        // of the guest root" and shards it by image,
        // exactly the init-mode distribution.
        procs.insert(pid, ps);
        vcreds.insert(pid, (def.vuid, def.vgid));
        coord.register_pid(pid, (def.vuid, def.vgid));
        self.pending_launch.insert(pid);
        self.svcs[idx].state = SvcState::Running {
            pid,
            started: Instant::now(),
        };
        self.svcs[idx].manual_stop = false;
        self.notify_svc(def.name, "running");
        hb!("start {} pid={pid} vuid={} vgid={} argv={:?}",
            def.name, def.vuid, def.vgid, def.argv);
        true
    }
}

impl HostBoot {
    /// A service instance exited (spec 3.5). Called
    /// from both reap seats: W0-traced services exit
    /// through the tracer exit branch; handed-off
    /// services are reaped by their worker first and
    /// then by W0 as parent (non-tracee child seat).
    /// Returns true when the pid was a service.
    pub fn on_service_exit(
        &mut self,
        pid: i32,
        exit_desc: &str,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) -> bool {
        self.pending_launch.remove(&pid);
        let Some(idx) =
            self.svcs.iter().position(|s| s.pid() == Some(pid))
        else {
            return false;
        };
        let def = &SERVICES[idx];
        let started = match self.svcs[idx].state {
            SvcState::Running { started, .. } => started,
            // Stopping: started floor no longer
            // matters, manual_stop decides.
            _ => Instant::now(),
        };
        hb!("{} pid={pid} exited ({exit_desc})",
            def.name);
        if !def.oneshot {
            // init parity (signal_handler.c:66-70):
            // a dead resident service's process group
            // goes with it, so e.g. system_server
            // does not outlive its zygote tenure.
            unsafe { libc::kill(-pid, libc::SIGKILL) };
        }
        self.unlink_socket(def);
        self.svcs[idx].last_exit = exit_desc.to_string();
        if self.svcs[idx].pending_restart {
            // ctl.restart / ctl.start-while-stopping:
            // respawn at once, no restart floor.
            self.svcs[idx].pending_restart = false;
            hb!("{} ctl restart: respawning", def.name);
            self.spawn_service(idx, procs, vcreds, coord);
            return true;
        }
        match exit_decision(
            def.oneshot,
            self.svcs[idx].manual_stop,
            self.svcs[idx].restarts,
            started,
        ) {
            ExitDecision::Stopped => {
                self.svcs[idx].state = SvcState::Stopped;
                self.notify_svc(def.name, "stopped");
                hb!("{} stopped (oneshot/manual)", def.name);
            }
            ExitDecision::FatalCap => {
                self.svcs[idx].state = SvcState::Stopped;
                self.notify_svc(def.name, "stopped");
                hb!("FATAL {} restart cap {RESTART_CAP} \
reached; not restarting (exit={exit_desc})", def.name);
            }
            ExitDecision::RestartAt(at) => {
                self.svcs[idx].state =
                    SvcState::RestartWait { at };
                self.notify_svc(def.name, "restarting");
                let wait = at
                    .saturating_duration_since(Instant::now());
                hb!("{} restarting in {}ms (floor: \
started+5s)", def.name, wait.as_millis());
            }
        }
        true
    }

    /// Earliest instant tick() must run: a restart
    /// coming due or a stop grace expiring. Feeds
    /// next_stop's poll timeout.
    pub fn next_deadline(&self) -> Option<Instant> {
        self.svcs
            .iter()
            .filter_map(|s| match s.state {
                SvcState::RestartWait { at } => Some(at),
                SvcState::Stopping { kill_at, .. } => {
                    Some(kill_at)
                }
                _ => None,
            })
            .min()
    }

    /// Run due restarts and stop escalations.
    pub fn tick(
        &mut self,
        procs: &mut HashMap<i32, ProcState>,
        vcreds: &mut HashMap<i32, (u32, u32)>,
        coord: &mut CoordClient,
    ) {
        let now = Instant::now();
        for idx in 0..SERVICES.len() {
            match self.svcs[idx].state {
                SvcState::RestartWait { at } if at <= now => {
                    self.svcs[idx].restarts += 1;
                    hb!("restart {} #{} exit={}",
                        SERVICES[idx].name,
                        self.svcs[idx].restarts,
                        self.svcs[idx].last_exit);
                    self.spawn_service(
                        idx, procs, vcreds, coord,
                    );
                }
                SvcState::Stopping { pid, kill_at }
                    if kill_at <= now =>
                {
                    hb!("stop {} pid={pid}: grace expired, \
SIGKILL", SERVICES[idx].name);
                    unsafe { libc::kill(pid, libc::SIGKILL) };
                    // Stay Stopping; the exit reap
                    // settles it to Stopped. Push the
                    // deadline out so tick does not
                    // spin if the reap is slow.
                    self.svcs[idx].state = SvcState::Stopping {
                        pid,
                        kill_at: now + STOP_GRACE,
                    };
                }
                _ => {}
            }
        }
    }
}

impl HostBoot {
    /// stop semantics (spec 3.5): SIGTERM the
    /// service body, SIGKILL after the grace,
    /// manual stop never restarts. Callers since
    /// segment 2: ctl.stop and the bootanim
    /// trigger. Stopping an already-stopped
    /// service is a logged no-op and writes no
    /// init.svc.* (the trigger can fire during
    /// static load, before anything started).
    pub fn stop_service(&mut self, name: &str) {
        let Some(idx) =
            SERVICES.iter().position(|d| d.name == name)
        else {
            hb!("stop {name}: unknown service");
            return;
        };
        self.svcs[idx].manual_stop = true;
        self.svcs[idx].pending_restart = false;
        match self.svcs[idx].state {
            SvcState::Running { pid, .. } => {
                hb!("stop {name} pid={pid}: SIGTERM");
                unsafe { libc::kill(pid, libc::SIGTERM) };
                self.svcs[idx].state = SvcState::Stopping {
                    pid,
                    kill_at: Instant::now() + STOP_GRACE,
                };
                self.notify_svc(name, "stopping");
            }
            SvcState::RestartWait { .. } => {
                self.svcs[idx].state = SvcState::Stopped;
                self.notify_svc(name, "stopped");
                hb!("stop {name}: cancelled pending restart");
            }
            SvcState::Stopping { pid, .. } => {
                hb!("stop {name}: already stopping pid={pid}");
            }
            SvcState::Stopped => {
                hb!("stop {name}: already stopped");
            }
        }
    }

    /// Exec event seat: true when this pid is a
    /// spawned service completing its launch exec
    /// (caller flips its ProcState to compat).
    pub fn take_pending_launch(&mut self, pid: i32) -> bool {
        self.pending_launch.remove(&pid)
    }


    /// Session end (spec 3.5): SIGKILL every
    /// service process group plus whatever tracees
    /// W0 still holds, then drain waitpid briefly.
    /// Handed-off services are W0's children, so
    /// their exits land here after their worker
    /// reaps the ptrace side; descendants die by
    /// group kill and PTRACE_O_EXITKILL when the
    /// tracers exit.
    pub fn kill_all_drain(
        &mut self,
        procs: &HashMap<i32, ProcState>,
    ) {
        if self.prop_listen_fd >= 0 {
            unsafe { libc::close(self.prop_listen_fd) };
            self.prop_listen_fd = -1;
            let path = format!(
                "{}/dev/socket/property_service",
                self.rootfs
            );
            if let Ok(c) = CString::new(path) {
                unsafe { libc::unlink(c.as_ptr()) };
            }
        }
        for c in self.prop_clients.drain(..) {
            unsafe { libc::close(c.fd) };
        }
        let mut targets: Vec<i32> = Vec::new();
        for s in &self.svcs {
            if let Some(pid) = s.pid() {
                targets.push(pid);
            }
        }
        for p in procs.keys() {
            if !targets.contains(p) {
                targets.push(*p);
            }
        }
        hb!("session end: SIGKILL {} service/tracee \
pid(s) {:?}", targets.len(), targets);
        for pid in &targets {
            unsafe {
                libc::kill(-*pid, libc::SIGKILL);
                libc::kill(*pid, libc::SIGKILL);
            }
        }
        // Drain until every target is reaped. The
        // coordinator and workers are also W0
        // children but end by the death chain after
        // W0 exits, so they are not waited on here.
        let mut pending: HashSet<i32> =
            targets.iter().copied().collect();
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut reaped = 0usize;
        while !pending.is_empty() {
            let mut status: i32 = 0;
            let r = unsafe {
                libc::waitpid(-1, &mut status, WALL | libc::WNOHANG)
            };
            if r > 0 {
                reaped += 1;
                pending.remove(&r);
                continue;
            }
            if r < 0 && errno() == libc::ECHILD {
                break;
            }
            if Instant::now() >= deadline {
                hb!("session end drain: deadline, \
{reaped} reaped, {} left, giving up", pending.len());
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        hb!("session end drain done: {reaped} reaped");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fresh_area() -> Vec<u8> {
        let mut a = vec![0u8; PA_SIZE];
        prop_area_init(&mut a);
        a
    }

    #[test]
    fn area_header_and_first_prop_layout() {
        let mut a = fresh_area();
        assert_eq!(rd_u32(&a, 8), PA_MAGIC);
        assert_eq!(rd_u32(&a, 12), PA_VERSION);
        assert!(prop_set_area(&mut a, "ro.hardware", "paxvm")
            .applied);
        assert_eq!(prop_count(&a), 1);
        // toc[0] = namelen<<24 | info offset 1024.
        assert_eq!(rd_u32(&a, 32), (11 << 24) | 1024);
        // prop_info: name, serial len<<24, value.
        assert_eq!(&a[1024..1035], b"ro.hardware");
        assert_eq!(rd_u32(&a, 1024 + 32), 5 << 24);
        assert_eq!(&a[1060..1065], b"paxvm");
        assert_eq!(prop_get(&a, "ro.hardware"), Some("paxvm"));
        assert_eq!(prop_get(&a, "ro.missing"), None);
    }

    #[test]
    fn ro_first_write_wins() {
        let mut a = fresh_area();
        assert!(prop_set_area(&mut a, "ro.build.id", "first")
            .applied);
        assert!(!prop_set_area(&mut a, "ro.build.id", "second")
            .applied);
        assert_eq!(prop_get(&a, "ro.build.id"), Some("first"));
        // Non-ro updates apply and bump serial low bits.
        assert!(prop_set_area(&mut a, "pax.stage", "init")
            .applied);
        let off = prop_find(&a, "pax.stage").unwrap();
        let s1 = rd_u32(&a, off + 32);
        assert!(prop_set_area(&mut a, "pax.stage", "boot")
            .applied);
        let s2 = rd_u32(&a, off + 32);
        assert_eq!(prop_get(&a, "pax.stage"), Some("boot"));
        assert_eq!(s2 >> 24, 4);
        assert!(s2 & 0x00ff_ffff > s1 & 0x00ff_ffff);
        assert_eq!(s2 & 1, 0, "dirty bit cleared");
    }

    #[test]
    fn prop_name_value_limits() {
        let mut a = fresh_area();
        assert!(!prop_set_area(&mut a, "", "v").applied);
        assert!(!prop_set_area(
            &mut a,
            &"n".repeat(PROP_NAME_MAX),
            "v"
        )
        .applied);
        assert!(!prop_set_area(
            &mut a,
            "ok.name",
            &"v".repeat(PROP_VALUE_MAX)
        )
        .applied);
        assert!(prop_set_area(
            &mut a,
            &"n".repeat(PROP_NAME_MAX - 1),
            &"v".repeat(PROP_VALUE_MAX - 1)
        )
        .applied);
    }

    #[test]
    fn parse_prop_text_trims_and_skips() {
        let pairs = parse_prop_text(
            "# comment\nro.a=1\n  ro.b = two \nnoequals\n\
\npersist.x=y\n",
        );
        assert_eq!(
            pairs,
            vec![
                ("ro.a".to_string(), "1".to_string()),
                ("ro.b".to_string(), "two".to_string()),
                ("persist.x".to_string(), "y".to_string()),
            ]
        );
    }
}

#[cfg(test)]
mod tests2 {
    use super::*;

    #[test]
    fn load_order_ro_collision_and_oom() {
        // Spec 5.2 order: init ro.* land before
        // build.prop, so a colliding build.prop ro.*
        // loses; OOM props land last.
        let mut a = vec![0u8; PA_SIZE];
        prop_area_init(&mut a);
        for (k, v) in init_props_from_cmdline(
            "androidboot.hardware=paxvm \
androidboot.console=tty0",
        ) {
            assert!(prop_set_area(&mut a, &k, &v).applied, "{k}");
        }
        assert_eq!(prop_get(&a, "ro.hardware"), Some("paxvm"));
        assert_eq!(prop_get(&a, "ro.revision"), Some("0"));
        assert_eq!(prop_get(&a, "ro.factorytest"), Some("0"));
        assert_eq!(prop_get(&a, "ro.bootmode"), Some("unknown"));
        assert_eq!(prop_get(&a, "ro.serialno"), Some(""));
        for (k, v) in parse_prop_text(
            "ro.hardware=other\nro.build.id=GB\n",
        ) {
            prop_set_area(&mut a, &k, &v);
        }
        assert_eq!(prop_get(&a, "ro.hardware"), Some("paxvm"));
        assert_eq!(prop_get(&a, "ro.build.id"), Some("GB"));
        for (k, v) in OOM_PROPS {
            assert!(prop_set_area(&mut a, k, v).applied, "{k}");
        }
        assert_eq!(OOM_PROPS.len(), 18);
        assert_eq!(
            prop_get(&a, "ro.EMPTY_APP_MEM"),
            Some("8192")
        );
    }

    #[test]
    fn service_table_matches_spec() {
        assert_eq!(SERVICES.len(), 10);
        let names: Vec<&str> =
            SERVICES.iter().map(|d| d.name).collect();
        assert_eq!(
            names,
            [
                "servicemanager", "vold", "netd", "installd",
                "media", "surfaceflinger", "zygote",
                "bootanimation", "gbprobe", "paxprobe",
            ]
        );
        let by = |n: &str| {
            SERVICES.iter().find(|d| d.name == n).unwrap()
        };
        assert_eq!(
            by("zygote").socket,
            Some(("zygote", 0o666, 0, 0))
        );
        assert_eq!(
            by("installd").socket,
            Some(("installd", 0o600, 1000, 1000))
        );
        assert_eq!(
            (by("media").vuid, by("media").vgid),
            (1013, 1000)
        );
        assert_eq!(
            (by("bootanimation").vuid,
             by("bootanimation").vgid),
            (1003, 1003)
        );
        assert!(by("gbprobe").oneshot && by("paxprobe").oneshot);
        assert_eq!(
            SERVICES.iter().filter(|d| d.oneshot).count(),
            2
        );
        // init.svc.* names must fit PROP_NAME_MAX.
        for d in SERVICES.iter() {
            assert!(d.name.len() + 10 <= PROP_NAME_MAX);
        }
    }

    #[test]
    fn service_env_handover() {
        let zygote =
            SERVICES.iter().find(|d| d.name == "zygote").unwrap();
        let env = service_env(zygote);
        assert!(env.iter().any(|e| e
            == &format!(
                "ANDROID_PROPERTY_WORKSPACE={PROP_FD},{PA_SIZE}"
            )));
        assert!(env.iter().any(|e| e
            == &format!("ANDROID_SOCKET_zygote={SOCK_FD}")));
        assert!(env
            .iter()
            .any(|e| e.starts_with("BOOTCLASSPATH=/system/")));
        let mgr = &SERVICES[0];
        assert!(!service_env(mgr)
            .iter()
            .any(|e| e.starts_with("ANDROID_SOCKET_")));
    }

    #[test]
    fn exit_decision_rules() {
        let t0 = Instant::now();
        assert_eq!(
            exit_decision(true, false, 0, t0),
            ExitDecision::Stopped
        );
        assert_eq!(
            exit_decision(false, true, 0, t0),
            ExitDecision::Stopped
        );
        assert_eq!(
            exit_decision(false, false, RESTART_CAP, t0),
            ExitDecision::FatalCap
        );
        assert_eq!(
            exit_decision(false, false, 0, t0),
            ExitDecision::RestartAt(t0 + RESTART_FLOOR)
        );
    }

    #[test]
    fn check_perms_table() {
        // Root always; app uid never for service.*.
        assert!(check_perms("service.x", 0, 0));
        assert!(!check_perms("service.x", 10000, 10000));
        assert!(check_perms("service.x", AID_SYSTEM, 0));
        // debug./log. are shell's (probe cell 2 is
        // root, but adb shell writes ride this).
        assert!(check_perms("debug.fromprobe", AID_SHELL, 0));
        assert!(!check_perms("debug.fromprobe", 10000, 0));
        // ro. stripped before scan: ro.net.* is
        // radio/system territory, still not app.
        assert!(check_perms("ro.net.dns1", AID_RADIO, 0));
        assert!(!check_perms("ro.build.id", 10000, 10000));
        // Specific rows before general: net.dns is
        // radio's, net. is system's; both match
        // their owners, neither matches app.
        assert!(check_perms("net.dns1", AID_SYSTEM, 0));
        assert!(check_perms("net.hostname", AID_SYSTEM, 0));
        assert!(!check_perms("net.hostname", AID_RADIO, 0));
        // persist.* only via the three subtrees.
        assert!(check_perms("persist.sys.x", AID_SYSTEM, 0));
        assert!(!check_perms("persist.other", AID_SYSTEM, 0));
        // gid rows: none in property_perms carry a
        // nonzero gid, so gid alone never grants.
        assert!(!check_perms("service.x", 10000, AID_SYSTEM));
    }

    #[test]
    fn check_control_perms_rules() {
        assert!(check_control_perms("zygote", 0, 0));
        assert!(check_control_perms("zygote", AID_SYSTEM, 0));
        assert!(!check_control_perms("zygote", AID_SHELL, 0));
        assert!(check_control_perms("dumpstate", AID_SHELL, 0));
        assert!(check_control_perms("dumpstate", 10000, AID_LOG));
        assert!(!check_control_perms("dumpstate", 10000, 10000));
    }

    #[test]
    fn parse_prop_msg_shape() {
        let mut buf = [0u8; 128];
        buf[0..4].copy_from_slice(&1u32.to_le_bytes());
        buf[4..4 + 13].copy_from_slice(b"debug.fromprb");
        buf[36..36 + 3].copy_from_slice(b"yes");
        assert_eq!(
            parse_prop_msg(&buf),
            Some(("debug.fromprb".into(), "yes".into()))
        );
        // Unterminated tails are force-NULed.
        let mut full = [b'a'; 128];
        full[0..4].copy_from_slice(&1u32.to_le_bytes());
        let (n, v) = parse_prop_msg(&full).unwrap();
        assert_eq!(n.len(), PROP_NAME_MAX - 1);
        assert_eq!(v.len(), PROP_VALUE_MAX - 1);
        // Unknown cmd refused.
        buf[0..4].copy_from_slice(&2u32.to_le_bytes());
        assert_eq!(parse_prop_msg(&buf), None);
    }

    #[test]
    fn bootanim_trigger_and_stopped_noop() {
        // HostBoot over a leaked area: the trigger
        // write applies, stopping a never-started
        // bootanimation writes no init.svc.*.
        let mut area = vec![0u8; PA_SIZE];
        prop_area_init(&mut area);
        let mut hb = HostBoot::new("/nonexistent");
        hb.area = area.as_mut_ptr();
        assert!(hb.set_prop("service.bootanim.exit", "1"));
        assert_eq!(
            prop_get(&area, "service.bootanim.exit"),
            Some("1")
        );
        assert_eq!(
            prop_get(&area, "init.svc.bootanimation"),
            None
        );
        // Other values do not trigger (no crash,
        // plain write).
        assert!(hb.set_prop("service.bootanim.exit", "0"));
        std::mem::forget(area);
    }

    #[test]
    fn bootanim_alias_resolves() {
        // Framework name resolves to the table
        // name; the table name itself and unknown
        // names pass through unchanged (unknown
        // still hits unknown service downstream).
        assert_eq!(
            resolve_service_alias("bootanim"),
            "bootanimation"
        );
        assert_eq!(
            resolve_service_alias("bootanimation"),
            "bootanimation"
        );
        assert_eq!(
            resolve_service_alias("nosuchsvc"),
            "nosuchsvc"
        );
        assert!(SERVICES
            .iter()
            .any(|d| d.name
                == resolve_service_alias("bootanim")));
        assert!(!SERVICES
            .iter()
            .any(|d| d.name
                == resolve_service_alias("nosuchsvc")));
    }
}
