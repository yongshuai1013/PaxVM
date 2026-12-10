package com.yongshuai.paxvm

import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

class PropsDumpJudgeTest {
    @Test
    fun largeCompleteTableJudgesWhole() {
        // A table far larger than the real one (~50
        // entries): the verdict must see every line,
        // both markers, and all required keys -- the
        // capture path has no bound to hide behind.
        val lines = mutableListOf("paxprobe-props-begin")
        lines += "[ro.hardware]: [paxvm]"
        lines += "[ro.revision]: [0]"
        lines += "[pax.stage]: [boot]"
        for (i in 0 until 500) {
            lines += "[ro.filler.$i]: [value-$i]"
        }
        lines += "paxprobe-props-end"
        val v = judgePropsDump(lines)
        assertEquals(505, v.lines)
        assertTrue(v.hasBegin)
        assertTrue(v.hasEnd)
        assertEquals(emptyList<String>(), v.missingKeys)
    }

    @Test
    fun headTruncatedTableIsFlagged() {
        // The 0.9.177 field shape: begin marker and
        // the earliest-written properties missing,
        // tail intact.
        val lines = listOf(
            "[ro.build.fingerprint]: [generic/sdk/generic:2.3.7]",
            "[ro.FOREGROUND_APP_ADJ]: [0]",
            "[init.svc.zygote]: [running]",
            "paxprobe-props-end",
        )
        val v = judgePropsDump(lines)
        assertFalse(v.hasBegin)
        assertTrue(v.hasEnd)
        assertEquals(
            listOf("ro.hardware", "pax.stage", "ro.revision"),
            v.missingKeys,
        )
    }

    @Test
    fun emptyDumpIsFlagged() {
        val v = judgePropsDump(emptyList())
        assertEquals(0, v.lines)
        assertFalse(v.hasBegin)
        assertFalse(v.hasEnd)
        assertEquals(3, v.missingKeys.size)
    }
}
