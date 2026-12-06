import CollatzFinalExitDecision

namespace CollatzFinalSecondRise
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzExactDepth
open CollatzFinalSigned CollatzFinalLift
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

private theorem odd_le (t x : ℕ) : oddCount t x≤t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have f := ih (shortcut x)
    change x%2+oddCount t (shortcut x)≤t+1;omega

private theorem monotone_evens (d c : ℤ) (a r : ℕ) (h : a≤r) :
    evens d a c≤evens d r c := by
  have p := (compose d c a (r-a)).2
  rw [show a+(r-a)=r by omega] at p
  have tail := count_le d (atS d a c) (r-a)
  have head := count_le d c a
  unfold evens;omega

def Test (C a : ℕ) := (List.range ((C+6)/2)).all fun ix =>
  let d := ix+1
  decide (C+6<evens (den d) a (seed 44 d)+2*d)

theorem delay (k C a R w : ℕ) (start : 7≤R) (fit : a≤R)
    (form : X k+44=2^R*w) (test : Test C a=true) :
    ∀ d t, 0<d → d<k → t≤R+C → ¬BalancedAt k d t := by
  intro d t dp small early claimed
  have grade := (later early claimed).2
  have tar := from_hit k 0 44 R w 7 6 (by omega) start (by omega) (by decide +kernel) form
  simp only [Nat.sub_zero,Nat.mul_zero] at tar
  have vis := (family_lift k d 44 R w (by omega) form).2
  obtain ⟨_,os⟩ := clocks R C (X (k-d))
  obtain ⟨_,ot⟩ := clocks R C (X k)
  have cap := odd_le C (landing R (X (k-d)))
  have room := count_le (den d) (seed 44 d) R
  have bound : evens (den d) R (seed 44 d)+2*d≤C+6 := by dsimp [evens];omega
  have mem : d-1∈List.range ((C+6)/2) := List.mem_range.mpr (by omega)
  have ck := List.all_eq_true.mp test (d-1) mem
  simp only [show d-1+1=d by omega,decide_eq_true_eq] at ck
  have m := monotone_evens (den d) (seed 44 d) a R fit
  omega

theorem after_forty (k R w : ℕ) (big : 135≤R) (form : X k+44=2^R*w) :
    ∀ d t, 0<d → d<k → t≤R+40 → ¬BalancedAt k d t :=
  delay k 40 135 R w (by omega) big form (by decide +kernel)

#print axioms after_forty
end CollatzFinalSecondRise
