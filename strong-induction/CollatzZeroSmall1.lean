import CollatzZeroFinite

namespace CollatzZeroSmall
open CollatzZeroFinite CollatzZero CollatzOneOddIndex
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem at5 : Stopped (h 5) (CollatzPostRise.Q 5) (m 5) := sound 5 0 1 5 (by decide +kernel)
theorem at9 : Stopped (h 9) (CollatzPostRise.Q 9) (m 9) := sound 9 0 1 5 (by decide +kernel)
theorem at13 : Stopped (h 13) (CollatzPostRise.Q 13) (m 13) := sound 13 0 1 5 (by decide +kernel)
theorem at17 : Stopped (h 17) (CollatzPostRise.Q 17) (m 17) := sound 17 0 1 5 (by decide +kernel)
theorem at21 : Stopped (h 21) (CollatzPostRise.Q 21) (m 21) := sound 21 0 1 5 (by decide +kernel)
theorem at25 : Stopped (h 25) (CollatzPostRise.Q 25) (m 25) := sound 25 0 1 5 (by decide +kernel)
theorem at29 : Stopped (h 29) (CollatzPostRise.Q 29) (m 29) := sound 29 0 1 5 (by decide +kernel)
theorem at33 : Stopped (h 33) (CollatzPostRise.Q 33) (m 33) := sound 33 0 1 5 (by decide +kernel)
theorem at37 : Stopped (h 37) (CollatzPostRise.Q 37) (m 37) := sound 37 0 1 5 (by decide +kernel)
theorem at41 : Stopped (h 41) (CollatzPostRise.Q 41) (m 41) := sound 41 0 1 5 (by decide +kernel)
theorem at45 : Stopped (h 45) (CollatzPostRise.Q 45) (m 45) := sound 45 0 1 5 (by decide +kernel)
theorem at49 : Stopped (h 49) (CollatzPostRise.Q 49) (m 49) := sound 49 0 1 5 (by decide +kernel)
theorem at53 : Stopped (h 53) (CollatzPostRise.Q 53) (m 53) := sound 53 0 1 5 (by decide +kernel)
theorem at57 : Stopped (h 57) (CollatzPostRise.Q 57) (m 57) := sound 57 0 1 5 (by decide +kernel)
theorem at61 : Stopped (h 61) (CollatzPostRise.Q 61) (m 61) := sound 61 0 1 5 (by decide +kernel)
theorem at65 : Stopped (h 65) (CollatzPostRise.Q 65) (m 65) := sound 65 0 1 5 (by decide +kernel)
theorem at69 : Stopped (h 69) (CollatzPostRise.Q 69) (m 69) := sound 69 0 1 5 (by decide +kernel)
theorem at73 : Stopped (h 73) (CollatzPostRise.Q 73) (m 73) := sound 73 0 1 5 (by decide +kernel)
theorem at77 : Stopped (h 77) (CollatzPostRise.Q 77) (m 77) := sound 77 0 1 5 (by decide +kernel)
theorem at81 : Stopped (h 81) (CollatzPostRise.Q 81) (m 81) := sound 81 0 1 5 (by decide +kernel)
theorem at85 : Stopped (h 85) (CollatzPostRise.Q 85) (m 85) := sound 85 0 1 5 (by decide +kernel)
end CollatzZeroSmall
