import CollatzRiseHeightBand

/-! The actual family including the small parameters, and finite checks of
the suggested ordinary-only clock at H=2. -/
namespace CollatzRiseChecks
open CollatzStrongInduction CollatzExactDepth CollatzMersenneHeight CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem family_units (H n : ℕ) (p : 0<n) (unit : n%3≠0)
    (bound : n≤4*((Q H+127)/128)-3) : Route (Q H) (3^(E H)-1) n := by
  by_cases zero : H=0
  · subst H
    have one : 4*((Q 0+127)/128)-3=1 := by decide
    have small : n=1 := by omega
    subst n; exact Route.one (by decide)
  have ek : E H=2*(3^H+1) := by unfold E; omega
  have pe : 2^(E H)=4^(3^H+1) := by rw [ek,pow_mul]; rfl
  have mod := (by decide : 4 ≡ 1 [MOD 3]).pow (3^H+1)
  change 4^(3^H+1)%3=1^(3^H+1)%3 at mod
  rw [one_pow] at mod
  have powpos : 0<2^(E H) := by positivity
  have qf : 3*Q H+1=2^(E H) := by dsimp only [Q,mers]; omega
  have h3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤H by omega)
  exact CollatzRiseHeightBand.through_predecessor_bound _ _ _ (by norm_num at h3; omega)
    (by omega) qf p unit bound

private def clearOfSmaller (n : ℕ) : ℕ → ℕ → Bool
  | 0,y => decide (n≤y ∨ y%3=0)
  | t+1,y => decide (n≤y ∨ y%3=0) && (clearOfSmaller n t (2*y) &&
    (if y%3=2 then clearOfSmaller n t ((2*y-1)/3) else true))

private theorem sound (n t y : ℕ) (ok : clearOfSmaller n t y=true)
    (s j : ℕ) (small : s<n) (unit : s%3≠0) (within : j≤t) : landing j s≠y := by
  induction t generalizing y j with
  | zero =>
    have base := of_decide_eq_true ok
    have eq : j=0 := by omega
    rw [eq]; change s≠y; omega
  | succ t ih =>
    simp only [clearOfSmaller,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases j with
    | zero => change s≠y; omega
    | succ j =>
      intro eq
      have go := (clocks j 1 s).1
      change landing (j+1) s=shortcut (landing j s) at go
      rw [eq] at go
      by_cases even : (landing j s)%2=0
      · rw [shortcut,if_pos even] at go
        exact ih (2*y) ok.2.1 j (by omega) (by omega)
      · rw [shortcut,if_neg even] at go
        have r : y%3=2 := by omega
        have right := ok.2.2
        rw [if_pos r] at right
        exact ih ((2*y-1)/3) right j (by omega) (by omega)

private def screen (n : ℕ) := (List.range 21).all
  (fun i => clearOfSmaller n 20 (landing i (24*n+19)))

private theorem checks : screen 10015=true ∧ screen 10879=true := by decide +kernel

theorem short_clock_fails (n s i j : ℕ) (which : n=10015 ∨ n=10879)
    (small : s<n) (unit : s%3≠0) (ci : i≤20) (cj : j≤20) :
    landing j s≠landing i (24*n+19) := by
  have cert : screen n=true := by rcases which with rfl|rfl; exact checks.1; exact checks.2
  exact sound _ _ _ (List.all_eq_true.mp cert i (List.mem_range.mpr (by omega))) s j small unit cj

theorem later_descents : landing 30 (24*10015+19)=9637 ∧ landing 35 (24*10879+19)=8833 := by
  decide +kernel

end CollatzRiseChecks
