import CollatzZeroBase

namespace CollatzZeroLicenses
open CollatzStrongInduction CollatzZero CollatzCrest CollatzForcedTransfer CollatzTriplingCertificate CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem numerical_root (hh q : ℕ) (big : 56≤hh) (form : 3*q+1=2^hh) (qtag : q%9=1)
    (prior : Prior q) :
    let c0 := (2^(hh-6)-1)/3
    let c1 := 2^(hh-4)-3
    c0%6=1 ∧ c0<q ∧ c1%6=1 ∧ c1<q ∧ Good (3*2^(hh-5)-5) := by
  intro c0 c1
  let u := 2^(hh-18)
  have pos : 0<u := by dsimp [u]; positivity
  have a : 2^hh=262144*u := by simpa [u] using power_split hh 0 18 (by omega) (by omega)
  have b : 2^(hh-6)=4096*u := power_split hh 6 18 (by omega) (by omega)
  have c : 2^(hh-4)=16384*u := power_split hh 4 18 (by omega) (by omega)
  have f : 2^(hh-5)=8192*u := power_split hh 5 18 (by omega) (by omega)
  have g : 2^(hh-7)=2048*u := power_split hh 7 18 (by omega) (by omega)
  have ur : u%9=4 := by omega
  have ctag : c0%6=1 := by dsimp [c0]; omega
  have dtag : c1%6=1 := by dsimp [c1]; omega
  have cl : c0<q := by dsimp [c0]; omega
  have dl : c1<q := by dsimp [c1]; omega
  have up : shortcut c0=2^(hh-7) := by rw [shortcut,if_neg (by omega)]; dsimp [c0]; omega
  have powgood : Good (2^(hh-7)) := by
    have eq := halves (hh-7) 1
    rw [Nat.mul_one] at eq
    exact (landing_good _ _).mpr (eq.symm ▸ good_one)
  have low := prior c0 cl ctag ((shortcut_good _).mpr (up.symm ▸ powgood))
  have mid : landing 3 c1=landing 1 (3*c0) := by
    have x := negative 3 c1 3 (2048*u) 1 1 (by dsimp [c1]; omega) (by decide)
    have y := negative 1 (3*c0) 1 (2048*u) 1 1 (by dsimp [c0]; omega) (by decide)
    omega
  have high := prior c1 dl dtag ((same mid).mpr low)
  have last : landing 5 (3*c1)=landing 4 (3*2^(hh-5)-5) := by
    have x := negative 5 (3*c1) 9 (1536*u) 3 7 (by dsimp [c1]; omega) (by decide)
    have y := negative 4 (3*2^(hh-5)-5) 5 (1536*u) 3 7 (by omega) (by decide)
    omega
  exact ⟨ctag,cl,dtag,dl,(same last).mp high⟩

end CollatzZeroLicenses
