import CollatzZeroCore

/-! Separate numerical and restricted-index licenses. All charged edges are forward. -/
namespace CollatzZeroLicenses
open CollatzStrongInduction CollatzZero CollatzCrest CollatzForcedTransfer
open CollatzTriplingCertificate CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Small (q : ℕ) := ∀ n, 0<n → 128*n<q → Good n
def Pay7 (q : ℕ) := ∀ b, b<q → b%12=7 → Phi b

theorem numerical_small {q : ℕ} (prior : Prior q) : Small q :=
  fun _ p l => below_least prior p l

theorem numerical_seven {q : ℕ} (prior : Prior q) : Pay7 q :=
  fun b c t => prior b c (by omega)

theorem seven_small {q : ℕ} (prior : Pay7 q) : Small q := by
  intro n p l
  exact CollatzOneOddDescent.bounded n n p (by omega) (fun b c t => prior b (by omega) t)

theorem negative (t x c u p e : ℕ) (form : x+c=2^t*u)
    (word : magnitudeEnd t c=e ∧ magnitudeCount t c=p) : landing t x+e=3^p*u := by
  have a := (complementary t x c u form).1
  rwa [word.1,word.2] at a

theorem power_split (hh d a : ℕ) (fit : d≤a) (room : a≤hh) :
    2^(hh-d)=2^(a-d)*2^(hh-a) := by rw [←pow_add,show a-d+(hh-a)=hh-d by omega]

theorem cutoff_inputs (hh q : ℕ) (big : 56≤hh) (form : 3*q+1=2^hh) :
    0<2^(hh-10)-7 ∧ 128*(2^(hh-10)-7)<q ∧
    0<2^(hh-9)-5 ∧ 128*(2^(hh-9)-5)<q := by
  let u := 2^(hh-18)
  have pos : 0<u := by dsimp [u]; positivity
  have a : 2^hh=262144*u := by simpa [u] using power_split hh 0 18 (by omega) (by omega)
  have b : 2^(hh-10)=256*u := power_split hh 10 18 (by omega) (by omega)
  have c : 2^(hh-9)=512*u := power_split hh 9 18 (by omega) (by omega)
  omega


end CollatzZeroLicenses
