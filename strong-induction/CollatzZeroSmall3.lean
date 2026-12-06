import CollatzZeroFinite

namespace CollatzZeroSmall
open CollatzZeroFinite CollatzZero CollatzOneOddIndex
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem at7 : Stopped (h 7) (CollatzPostRise.Q 7) (m 7) := sound 7 0 0 15 (by decide +kernel)
theorem at11 : Stopped (h 11) (CollatzPostRise.Q 11) (m 11) := sound 11 0 1 12 (by decide +kernel)
theorem at15 : Stopped (h 15) (CollatzPostRise.Q 15) (m 15) := sound 15 0 0 8 (by decide +kernel)
theorem at19 : Stopped (h 19) (CollatzPostRise.Q 19) (m 19) := sound 19 2 0 39 (by decide +kernel)
theorem at23 : Stopped (h 23) (CollatzPostRise.Q 23) (m 23) := sound 23 0 1 11 (by decide +kernel)
theorem at27 : Stopped (h 27) (CollatzPostRise.Q 27) (m 27) := sound 27 0 1 18 (by decide +kernel)
theorem at31 : Stopped (h 31) (CollatzPostRise.Q 31) (m 31) := sound 31 2 0 87 (by decide +kernel)
theorem at35 : Stopped (h 35) (CollatzPostRise.Q 35) (m 35) := sound 35 1 0 15 (by decide +kernel)
theorem at39 : Stopped (h 39) (CollatzPostRise.Q 39) (m 39) := sound 39 0 0 9 (by decide +kernel)
theorem at43 : Stopped (h 43) (CollatzPostRise.Q 43) (m 43) := sound 43 0 0 18 (by decide +kernel)
theorem at47 : Stopped (h 47) (CollatzPostRise.Q 47) (m 47) := sound 47 0 0 8 (by decide +kernel)
theorem at51 : Stopped (h 51) (CollatzPostRise.Q 51) (m 51) := sound 51 1 0 289 (by decide +kernel)
theorem at55 : Stopped (h 55) (CollatzPostRise.Q 55) (m 55) := sound 55 0 0 10 (by decide +kernel)
theorem at59 : Stopped (h 59) (CollatzPostRise.Q 59) (m 59) := sound 59 0 2 111 (by decide +kernel)
theorem at63 : Stopped (h 63) (CollatzPostRise.Q 63) (m 63) := sound 63 3 0 122 (by decide +kernel)
theorem at67 : Stopped (h 67) (CollatzPostRise.Q 67) (m 67) := sound 67 0 2 456 (by decide +kernel)
theorem at71 : Stopped (h 71) (CollatzPostRise.Q 71) (m 71) := sound 71 6 0 200 (by decide +kernel)
theorem at75 : Stopped (h 75) (CollatzPostRise.Q 75) (m 75) := sound 75 0 0 15 (by decide +kernel)
theorem at79 : Stopped (h 79) (CollatzPostRise.Q 79) (m 79) := sound 79 0 0 8 (by decide +kernel)
theorem at83 : Stopped (h 83) (CollatzPostRise.Q 83) (m 83) := sound 83 0 0 12 (by decide +kernel)
theorem at87 : Stopped (h 87) (CollatzPostRise.Q 87) (m 87) := sound 87 0 1 14 (by decide +kernel)
end CollatzZeroSmall
