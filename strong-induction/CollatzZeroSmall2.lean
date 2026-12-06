import CollatzZeroFinite

namespace CollatzZeroSmall
open CollatzZeroFinite CollatzZero CollatzOneOddIndex
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem at6 : Stopped (h 6) (CollatzPostRise.Q 6) (m 6) := sound 6 0 0 40 (by decide +kernel)
theorem at10 : Stopped (h 10) (CollatzPostRise.Q 10) (m 10) := sound 10 0 1 68 (by decide +kernel)
theorem at14 : Stopped (h 14) (CollatzPostRise.Q 14) (m 14) := sound 14 0 0 14 (by decide +kernel)
theorem at18 : Stopped (h 18) (CollatzPostRise.Q 18) (m 18) := sound 18 0 3 207 (by decide +kernel)
theorem at22 : Stopped (h 22) (CollatzPostRise.Q 22) (m 22) := sound 22 0 0 9 (by decide +kernel)
theorem at26 : Stopped (h 26) (CollatzPostRise.Q 26) (m 26) := sound 26 1 0 17 (by decide +kernel)
theorem at30 : Stopped (h 30) (CollatzPostRise.Q 30) (m 30) := sound 30 2 0 48 (by decide +kernel)
theorem at34 : Stopped (h 34) (CollatzPostRise.Q 34) (m 34) := sound 34 9 0 186 (by decide +kernel)
theorem at38 : Stopped (h 38) (CollatzPostRise.Q 38) (m 38) := sound 38 0 1 248 (by decide +kernel)
theorem at42 : Stopped (h 42) (CollatzPostRise.Q 42) (m 42) := sound 42 0 3 78 (by decide +kernel)
theorem at46 : Stopped (h 46) (CollatzPostRise.Q 46) (m 46) := sound 46 0 0 13 (by decide +kernel)
theorem at50 : Stopped (h 50) (CollatzPostRise.Q 50) (m 50) := sound 50 1 0 88 (by decide +kernel)
theorem at54 : Stopped (h 54) (CollatzPostRise.Q 54) (m 54) := sound 54 4 0 51 (by decide +kernel)
theorem at58 : Stopped (h 58) (CollatzPostRise.Q 58) (m 58) := sound 58 1 0 20 (by decide +kernel)
theorem at62 : Stopped (h 62) (CollatzPostRise.Q 62) (m 62) := sound 62 0 0 14 (by decide +kernel)
theorem at66 : Stopped (h 66) (CollatzPostRise.Q 66) (m 66) := sound 66 0 0 20 (by decide +kernel)
theorem at70 : Stopped (h 70) (CollatzPostRise.Q 70) (m 70) := sound 70 0 0 11 (by decide +kernel)
theorem at74 : Stopped (h 74) (CollatzPostRise.Q 74) (m 74) := sound 74 0 0 29 (by decide +kernel)
theorem at78 : Stopped (h 78) (CollatzPostRise.Q 78) (m 78) := sound 78 0 2 37 (by decide +kernel)
theorem at82 : Stopped (h 82) (CollatzPostRise.Q 82) (m 82) := sound 82 1 0 17 (by decide +kernel)
theorem at86 : Stopped (h 86) (CollatzPostRise.Q 86) (m 86) := sound 86 0 0 9 (by decide +kernel)
end CollatzZeroSmall
