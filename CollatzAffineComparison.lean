import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# The comparison maps do not determine Collatz fate

The comparison family from Left to Solve note 1056539 acts on odd inputs.
This file gives an integer normal form invariant under doubling, tripling,
and both families `3^(k+2)*m ± 2` for every odd m and every k.
It classifies the common pointwise invariants. Its values at 1 and 5 differ,
although the ordinary Collatz trajectory from 5 reaches 1.
-/

namespace CollatzAffineComparison

/-- Finite paths for the ordinary signed rule on integers. The parameter is +1 or -1
in the two applications. -/
inductive Reaches (e : ℤ) : ℤ → ℤ → Prop where
  | halve (x : ℤ) : Reaches e (2 * x) x
  | triple (x : ℤ) (hx : x % 2 = 1) : Reaches e x (3 * x + e)
  | trans {x y z : ℤ} : Reaches e x y → Reaches e y z → Reaches e x z

/-- The two signed maps have reflected ordinary trajectories at the two neighbors
of the same even starting integer. Taking e = ±1 and s = k+1 recovers both families. -/
theorem reflected_trace (e : ℤ) (he : e % 2 = 1) (k : ℕ) (m : ℤ) :
    Reaches e (2 * 4 ^ k * m + e) (3 ^ (k + 1) * m + 2 * e) := by
  induction k generalizing m with
  | zero =>
    have h := Reaches.triple (e := e) (2 * m + e) (by omega)
    rw [show 3 * (2 * m + e) + e = 2 * (3 * m + 2 * e) by ring] at h
    simpa using h.trans (Reaches.halve _)
  | succ k ih =>
    let z : ℤ := 4 ^ k * m
    have h := Reaches.triple (e := e) (8 * z + e) (by omega)
    rw [show 3 * (8 * z + e) + e = 2 * (2 * (6 * z + e)) by ring] at h
    have h' := (h.trans (Reaches.halve _)).trans (Reaches.halve _)
    have htail := ih (3 * m)
    rw [show 2 * 4 ^ k * (3 * m) + e = 6 * z + e by dsimp [z]; ring] at htail
    convert h'.trans htail using 1 <;> simp only [z, pow_succ] <;> ring

/-- Remove the first applicable factor or affine suffix. Zero is a convenience. -/
def root (n : ℕ) : ℕ :=
  if n < 2 then n
  else if n % 2 = 0 then root (n / 2)
  else if n % 3 = 0 then root (n / 3)
  else if n % 9 = 2 then root ((n - 2) / 9)
  else if n % 9 = 7 then root ((n + 2) / 9)
  else n
termination_by n
decreasing_by all_goals omega

theorem root_double (n : ℕ) : root (2 * n) = root n := by
  by_cases hz : n = 0
  · simp [hz]
  · rw [root.eq_def (2 * n)]
    simp [show ¬ 2 * n < 2 by omega]

theorem root_triple (n : ℕ) : root (3 * n) = root n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    by_cases he : n % 2 = 0
    · have hmul : 3 * n = 2 * (3 * (n / 2)) := by omega
      have hd : 2 * (n / 2) = n := by omega
      calc
        root (3 * n) = root (3 * (n / 2)) := by rw [hmul, root_double]
        _ = root (n / 2) := ih (n / 2) (by omega)
        _ = root n := by rw [← root_double (n / 2), hd]
    · rw [root.eq_def (3 * n)]
      simp [show ¬ 3 * n < 2 by omega, show (3 * n) % 2 ≠ 0 by omega]

theorem root_nine_add (m : ℕ) (hm : m % 2 = 1) :
    root (9 * m + 2) = root m := by
  rw [root.eq_def (9 * m + 2)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (9 * m + 2 - 2) / 9 = m by omega]

theorem root_nine_sub (m : ℕ) (hm : m % 2 = 1) :
    root (9 * m - 2) = root m := by
  rw [root.eq_def (9 * m - 2)]
  have ha : (9 * m - 2 + 2) / 9 = m := by omega
  simp [show ¬ 9 * m - 2 < 2 by omega, show (9 * m - 2) % 2 ≠ 0 by omega,
    show (9 * m - 2) % 3 ≠ 0 by omega, show (9 * m - 2) % 9 = 7 by omega, ha]

private theorem pow_three_action (k m : ℕ) :
    root (3 ^ k * m) = root m ∧ (3 ^ k * m) % 2 = m % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 3 ^ (k + 1) * m = 3 * (3 ^ k * m) := by rw [pow_succ]; ring
    rw [h, root_triple]
    exact ⟨ih.1, by omega⟩

theorem signed_family (k m : ℕ) (hm : m % 2 = 1) :
    root (3 ^ (k + 2) * m + 2) = root m ∧
    root (3 ^ (k + 2) * m - 2) = root m := by
  obtain ⟨hr, hp⟩ := pow_three_action k m
  have he : 3 ^ (k + 2) * m = 9 * (3 ^ k * m) := by rw [pow_add]; ring
  rw [he, root_nine_add _ (hp.trans hm), root_nine_sub _ (hp.trans hm), hr]
  exact ⟨rfl, rfl⟩

/-- An arbitrary labeling satisfying the four generator identities factors through root. -/
theorem factors_through_root {α : Type*} (f : ℕ → α)
    (hd : ∀ n, f (2 * n) = f n) (ht : ∀ n, f (3 * n) = f n)
    (hp : ∀ m, m % 2 = 1 → f (9 * m + 2) = f m)
    (hm : ∀ m, m % 2 = 1 → f (9 * m - 2) = f m) (n : ℕ) :
    f (root n) = f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [root.eq_def n]
    split
    · rfl
    split
    · rw [ih _ (by omega), ← hd (n / 2), show 2 * (n / 2) = n by omega]
    split
    · rw [ih _ (by omega), ← ht (n / 3), show 3 * (n / 3) = n by omega]
    split
    · have hodd : ((n - 2) / 9) % 2 = 1 := by omega
      rw [ih _ (by omega), ← hp _ hodd, show 9 * ((n - 2) / 9) + 2 = n by omega]
    split
    · have hodd : ((n + 2) / 9) % 2 = 1 := by omega
      rw [ih _ (by omega), ← hm _ hodd, show 9 * ((n + 2) / 9) - 2 = n by omega]
    · rfl

theorem root_idempotent (n : ℕ) : root (root n) = root n :=
  factors_through_root root root_double root_triple root_nine_add root_nine_sub n

theorem roots_one_five : root 1 = 1 ∧ root 5 = 5 := by
  constructor <;> conv_lhs => rw [root.eq_def]
  all_goals decide

theorem separated_ordinary_orbit : Reaches 1 5 1 ∧ root 5 ≠ root 1 := by
  have h : Reaches 1 5 16 := Reaches.triple 5 (by decide)
  exact ⟨(((h.trans (Reaches.halve 8)).trans (Reaches.halve 4)).trans
    (Reaches.halve 2)).trans (Reaches.halve 1), by
      rw [roots_one_five.1, roots_one_five.2]; decide⟩

/-- Terminal values whose first ordinary odd step is a power of two. -/
def knownRoot : ℕ → ℕ
  | 0 => 5
  | k + 1 => 262144 * knownRoot k + 87381

theorem knownRoot_formula (k : ℕ) :
    knownRoot k % 18 = 5 ∧ 3 * knownRoot k + 1 = 2 ^ (18 * k + 4) ∧
      k + 5 ≤ knownRoot k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 18 * (k + 1) + 4 = (18 * k + 4) + 18 := by omega
    rw [knownRoot, he, pow_add, ← ih.2.1]
    exact ⟨by omega, by ring, by omega⟩

theorem knownRoot_terminal (k : ℕ) : root (knownRoot k) = knownRoot k := by
  have hr := (knownRoot_formula k).1
  rw [root.eq_def]
  simp only [if_neg (show ¬ knownRoot k < 2 by omega),
    if_neg (show knownRoot k % 2 ≠ 0 by omega),
    if_neg (show knownRoot k % 3 ≠ 0 by omega),
    if_neg (show knownRoot k % 9 ≠ 2 by omega),
    if_neg (show knownRoot k % 9 ≠ 7 by omega)]

/-- Every desired coloring of terminal integers gives an exact comparison label. -/
theorem label_of_roots {α : Type*} (color : ℕ → α) :
    (∀ n, color (root (2 * n)) = color (root n)) ∧
    (∀ n, color (root (3 * n)) = color (root n)) ∧
    (∀ k m, m % 2 = 1 →
      color (root (3 ^ (k + 2) * m + 2)) = color (root m) ∧
      color (root (3 ^ (k + 2) * m - 2)) = color (root m)) := by
  exact ⟨fun n => congrArg color (root_double n), fun n => congrArg color (root_triple n),
    fun k m h => ⟨congrArg color (signed_family k m h).1,
      congrArg color (signed_family k m h).2⟩⟩

end CollatzAffineComparison
