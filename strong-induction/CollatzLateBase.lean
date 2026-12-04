import CollatzStrongInduction

/-! A finite base for the late parity-count criterion. The computation below
checks first descent using the Lean kernel and ordinary natural numbers. -/
namespace CollatzLateBase
open CollatzStrongInduction

theorem step_pos {x : ℕ} (hx : 0<x) : 0<shortcut x := by
  unfold shortcut
  split <;> omega

theorem land_pos (t : ℕ) {x : ℕ} (hx : 0<x) : 0<landing t x := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih (step_pos hx)

private def below : ℕ → ℕ → ℕ → Bool
  | 0, n, x => decide (x<n)
  | t+1, n, x => if x<n then true else below t n (shortcut x)

private theorem below_sound (t n x : ℕ) (h : below t n x=true) :
    ∃ s, landing s x<n := by
  induction t generalizing x with
  | zero =>
    exact ⟨0,by simpa [below,landing] using h⟩
  | succ t ih =>
    by_cases small : x<n
    · exact ⟨0,small⟩
    · have child : below t n (shortcut x)=true := by simpa [below,small] using h
      obtain ⟨s,hs⟩ := ih _ child
      exact ⟨s+1,hs⟩

private def checkInterval : ℕ → ℕ → Bool
  | 0, lo => if lo≤1 then true else below 512 lo lo
  | d+1, lo => checkInterval d lo && checkInterval d (lo+2^d)

private theorem interval_sound (d lo : ℕ) (check : checkInterval d lo=true) :
    ∀ n, lo≤n → n<lo+2^d → 1<n → ∃ s, landing s n<n := by
  induction d generalizing lo with
  | zero =>
    intro n h1 h2 hn
    simp only [pow_zero] at h2
    have eq : n=lo := by omega
    subst n
    exact below_sound _ _ _ (by simpa [checkInterval,show ¬lo≤1 by omega] using check)
  | succ d ih =>
    have h := Bool.and_eq_true_iff.mp check
    intro n low high more
    rw [pow_succ] at high
    by_cases left : n<lo+2^d
    · exact ih _ h.1 _ low left more
    · exact ih _ h.2 _ (by omega) (by omega) more

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem checked : checkInterval 17 1=true := by decide

theorem verified : Through (2^17) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn bound
    by_cases small : n=1
    · simpa [small] using good_one
    obtain ⟨s,hs⟩ := interval_sound 17 1 checked n hn (by omega) (by omega)
    exact (landing_good s n).mpr (ih _ hs (land_pos s hn) (by omega))

end CollatzLateBase
