import CollatzFirstCrossing

/-! A finite equal-clock comparison for normalized Mersenne starts. The
companion exact-integer replay discharges the two numerical H=90 premises. -/
namespace CollatzNormalizedGap
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue
open CollatzPostRise CollatzTriplingCertificate
set_option autoImplicit false

def shift (d x : ℕ) := 9^d*x+X d

theorem shift_eq (j d : ℕ) : X (j+d)=shift d (X j) := by
  have h := CollatzFirstCrossing.native_form (j+d)
  rw [pow_add,←CollatzFirstCrossing.native_form j] at h
  unfold shift
  nlinarith only [h,CollatzFirstCrossing.native_form d]

theorem lift (j d t r : ℕ) (rep : r=X j%2^t)
    (finite : landing t (shift d r)=landing t r)
    (counts : oddCount t r=oddCount t (shift d r)+2*d) :
    landing t (X (j+d))=landing t (X j) ∧
      oddCount t (X j)=oddCount t (X (j+d))+2*d := by
  let w := X j/2^t
  have lo : X j=r+2^t*w := by rw [rep]; exact (Nat.mod_add_div _ _).symm
  have hi : X (j+d)=shift d r+2^t*(9^d*w) := by
    rw [shift_eq,lo]; unfold shift; ring
  have nine : 3^(2*d)=9^d := by rw [pow_mul]; rfl
  rw [hi,lo,landing_cylinder,landing_cylinder,CollatzPowers.count_cylinder,CollatzPowers.count_cylinder]
  constructor
  · rw [finite,counts,pow_add,nine,Nat.mul_assoc]
  · exact counts

theorem gap_bound (s t k j x y : ℕ) (within : s≤t)
    (adjusted : 2*k+oddCount s x=2*j+oddCount s y) :
    2*(k-j)≤t-oddCount t x := by
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le within
  rw [eu,(clocks s u x).2]
  have p := CollatzRunVisitors.odds_le s y
  have tail := CollatzRunVisitors.odds_le u (landing s x)
  omega

theorem certified_at (H j d t r : ℕ) (large : 11≤H) (pos : 0<j) (pd : 0<d)
    (top : j+d=3^H+1) (prior : Prior (Q H)) (rep : r=X j%2^t)
    (finite : landing t (shift d r)=landing t r)
    (counts : oddCount t r=oddCount t (shift d r)+2*d) :
    Good (X (3^H+1)) ∧ Good (mers (E H)) := by
  have earlier := catalogue H large prior j pos (by omega)
  have meet := (lift j d t r rep finite counts).1
  rw [top] at meet
  have gx : Good (X (3^H+1)) := (landing_good t _).mpr (meet.symm ▸ (landing_good t _).mp earlier)
  have go := normal_arrival (3^H+1)
  rw [show 2*(3^H+1)=E H by unfold E; omega] at go
  exact ⟨gx,(landing_good _ _).mpr (go.symm ▸ gx)⟩

/-- These are finite parity calculations; the prior supplies the lower arm. -/
theorem h90_from_replay (prior : Prior (Q 90)) :
    let j := 3^90+1-2083
    let t := 50209895
    let r := X j%2^t
    landing t (shift 2083 r)=landing t r →
    oddCount t (shift 2083 r)=25104697 → oddCount t r=25108863 →
    Good (X (3^90+1)) ∧ Good (mers (E 90)) := by
  intro j t r hit high low
  apply certified_at 90 j 2083 t r (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) prior rfl hit
  omega

end CollatzNormalizedGap
