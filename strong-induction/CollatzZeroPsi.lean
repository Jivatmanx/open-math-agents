import CollatzZeroBase

namespace CollatzZeroLicenses
open CollatzStrongInduction CollatzZero CollatzCrest CollatzForcedTransfer
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem local_words (hh q : ℕ) (big : 56≤hh) (form : 3*q+1=2^hh) :
    let b := 6*q-83
    let S := 3*2^(hh-5)-5
    b%12=7 ∧ b<8*q-1 ∧ 128*(2^(hh-10)-1)<q ∧
    landing 19 b=landing 8 (2^(hh-10)-1) ∧ landing 12 (3*b)=landing 6 S := by
  intro b S
  let u := 2^(hh-18)
  have pos : 0<u := by dsimp [u]; positivity
  have a : 2^hh=262144*u := by simpa [u] using power_split hh 0 18 (by omega) (by omega)
  have m10 : 2^(hh-10)=256*u := power_split hh 10 18 (by omega) (by omega)
  have s5 : 2^(hh-5)=8192*u := power_split hh 5 18 (by omega) (by omega)
  have utag : u%3=1 := by omega
  have h1 := negative 19 b 85 u 8 1 (by dsimp [b]; omega) (by decide +kernel)
  have h2 := negative 8 (2^(hh-10)-1) 1 u 8 1 (by omega) (by decide +kernel)
  have h3 := negative 12 (3*b) 255 (384*u) 4 5 (by dsimp [b]; omega) (by decide +kernel)
  have h4 := negative 6 S 5 (384*u) 4 5 (by dsimp [S]; omega) (by decide +kernel)
  exact ⟨by dsimp [b]; omega, by dsimp [b]; omega, by omega,
    Nat.add_right_cancel (h1.trans h2.symm), Nat.add_right_cancel (h3.trans h4.symm)⟩

theorem local_root (hh q : ℕ) (big : 56≤hh) (form : 3*q+1=2^hh)
    (prior : Pay7 (8*q-1)) : Good (3*2^(hh-5)-5) := by
  obtain ⟨tag,less,cut,left,right⟩ := local_words hh q big form
  have p := (cutoff_inputs hh q big form).1
  have low := seven_small prior _ (by omega : 0<2^(hh-10)-1) (by omega)
  exact (same right).mp (prior _ less tag ((same left).mpr low))


end CollatzZeroLicenses
