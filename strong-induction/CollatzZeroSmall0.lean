import CollatzZeroFinite

namespace CollatzZeroSmall
open CollatzZeroFinite CollatzZero CollatzOneOddIndex
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem at4 : Stopped (h 4) (CollatzPostRise.Q 4) (m 4) := sound 4 0 1 40 (by decide +kernel)
theorem at8 : Stopped (h 8) (CollatzPostRise.Q 8) (m 8) := sound 8 0 2 196 (by decide +kernel)
theorem at12 : Stopped (h 12) (CollatzPostRise.Q 12) (m 12) := sound 12 0 1 13 (by decide +kernel)
theorem at16 : Stopped (h 16) (CollatzPostRise.Q 16) (m 16) := sound 16 1 0 39 (by decide +kernel)
theorem at20 : Stopped (h 20) (CollatzPostRise.Q 20) (m 20) := sound 20 0 1 54 (by decide +kernel)
theorem at24 : Stopped (h 24) (CollatzPostRise.Q 24) (m 24) := sound 24 0 1 14 (by decide +kernel)
theorem at28 : Stopped (h 28) (CollatzPostRise.Q 28) (m 28) := sound 28 1 0 24 (by decide +kernel)
theorem at32 : Stopped (h 32) (CollatzPostRise.Q 32) (m 32) := sound 32 0 1 13 (by decide +kernel)
theorem at36 : Stopped (h 36) (CollatzPostRise.Q 36) (m 36) := sound 36 0 0 15 (by decide +kernel)
theorem at40 : Stopped (h 40) (CollatzPostRise.Q 40) (m 40) := sound 40 0 0 28 (by decide +kernel)
theorem at44 : Stopped (h 44) (CollatzPostRise.Q 44) (m 44) := sound 44 0 0 63 (by decide +kernel)
theorem at48 : Stopped (h 48) (CollatzPostRise.Q 48) (m 48) := sound 48 0 0 15 (by decide +kernel)
theorem at52 : Stopped (h 52) (CollatzPostRise.Q 52) (m 52) := sound 52 0 0 19 (by decide +kernel)
theorem at56 : Stopped (h 56) (CollatzPostRise.Q 56) (m 56) := sound 56 0 1 96 (by decide +kernel)
theorem at60 : Stopped (h 60) (CollatzPostRise.Q 60) (m 60) := sound 60 0 2 112 (by decide +kernel)
theorem at64 : Stopped (h 64) (CollatzPostRise.Q 64) (m 64) := sound 64 0 2 897 (by decide +kernel)
theorem at68 : Stopped (h 68) (CollatzPostRise.Q 68) (m 68) := sound 68 2 0 56 (by decide +kernel)
theorem at72 : Stopped (h 72) (CollatzPostRise.Q 72) (m 72) := sound 72 1 0 15 (by decide +kernel)
theorem at76 : Stopped (h 76) (CollatzPostRise.Q 76) (m 76) := sound 76 10 0 852 (by decide +kernel)
theorem at80 : Stopped (h 80) (CollatzPostRise.Q 80) (m 80) := sound 80 0 0 13 (by decide +kernel)
theorem at84 : Stopped (h 84) (CollatzPostRise.Q 84) (m 84) := sound 84 0 0 41 (by decide +kernel)
theorem at88 : Stopped (h 88) (CollatzPostRise.Q 88) (m 88) := sound 88 0 2 47 (by decide +kernel)
end CollatzZeroSmall
