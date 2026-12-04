import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Count
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite ingredients for synchronization of consecutive Collatz starts

The shortcut map sends an odd x to (3*x+1)/2 and an even x to x/2.
A word records its parity bits in chronological order. The accompanying paper
contains the probability argument and specifies the imported scalar tail theorem.
-/

namespace CollatzBlockFusion

abbrev Word := List Bool

def numerator : Word → ℕ
  | [] => 0
  | false :: w => 2 * numerator w
  | true :: w => 3 ^ w.count true + 2 * numerator w

/-- An exact shortcut path. The odd branch equation forces x to be odd. -/
def runs : Word → ℕ → ℕ → Prop
  | [], x, y => x = y
  | false :: w, x, y => ∃ z, x = 2 * z ∧ runs w z y
  | true :: w, x, y => ∃ z, 3 * x + 1 = 2 * z ∧ runs w z y

private theorem power_three_odd (q x : ℕ) : 3 ^ q * x % 2 = x % 2 := by
  have h := Nat.ModEq.mul_right x (Nat.ModEq.pow q (by decide : 3 ≡ 1 [MOD 2]))
  simpa [Nat.ModEq] using h

theorem runs_iff (w : Word) (x y : ℕ) :
    runs w x y ↔ 2 ^ w.length * y = 3 ^ w.count true * x + numerator w := by
  induction w generalizing x with
  | nil => simp [runs, numerator, eq_comm]
  | cons bit w ih =>
    cases bit
    · simp only [runs, List.length_cons,
        show (false :: w).count true = w.count true by simp, numerator, pow_succ]
      constructor
      · rintro ⟨z, rfl, h⟩
        linear_combination 2 * (ih z).mp h
      · intro h
        have h' : 2 * (2 ^ w.length * y) =
            3 ^ w.count true * x + 2 * numerator w := by linear_combination h
        have he : 3 ^ w.count true * x % 2 = 0 := by omega
        have hx : x = 2 * (x / 2) := by rw [power_three_odd] at he; omega
        refine ⟨x / 2, hx, (ih _).mpr ?_⟩
        nth_rw 1 [hx] at h
        nlinarith
    · simp only [runs, List.length_cons, List.count_cons_self, numerator, pow_succ]
      constructor
      · rintro ⟨z, hz, h⟩
        linear_combination 2 * (ih z).mp h - 3 ^ w.count true * hz
      · intro h
        have he : 3 ^ w.count true * (3 * x + 1) % 2 = 0 := by
          have h' : 2 * (2 ^ w.length * y) =
              3 ^ w.count true * (3 * x + 1) + 2 * numerator w := by
            linear_combination h
          omega
        rw [power_three_odd] at he
        have hx : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
        refine ⟨_, hx, (ih _).mpr ?_⟩
        nlinarith [congrArg (fun z : ℕ => 3 ^ w.count true * z) hx]

theorem numerator_append (u v : Word) :
    numerator (u ++ v) = 3 ^ v.count true * numerator u + 2 ^ u.length * numerator v := by
  induction u with
  | nil => simp [numerator]
  | cons bit u ih =>
    cases bit <;> simp [numerator, ih, pow_succ, pow_add] <;> ring

theorem suffix_restriction (u v : Word) :
    numerator (u ++ v) % 3 ^ v.count true =
      (2 ^ u.length * numerator v) % 3 ^ v.count true := by
  rw [numerator_append, Nat.mul_add_mod_self_left]

/-- A suffix prescribing j ternary digits has exactly 3^h lifts modulo 3^(j+h). -/
theorem ternary_fibre_count (j h r : ℕ) (hr : r < 3 ^ j) :
    ((Finset.range (3 ^ (j + h))).filter (fun n => n % (3 ^ j) = r)).card = 3 ^ h := by
  let b : ℕ := 3 ^ j
  have hb : 0 < b := by dsimp [b]; positivity
  let lift : ℕ ↪ ℕ := ⟨fun k => b * k + r, fun x y he => by
    change b * x + r = b * y + r at he
    exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he)⟩
  have heq : (Finset.range (3 ^ (j + h))).filter (fun n => n % b = r) =
      (Finset.range (3 ^ h)).map lift := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hn, hres⟩
      refine ⟨n / b, (Nat.div_lt_iff_lt_mul hb).mpr ?_, ?_⟩
      · simpa [b, pow_add, mul_comm] using hn
      · change b * (n / b) + r = n
        rw [← hres, Nat.add_comm, Nat.mod_add_div]
    · rintro ⟨k, hk, rfl⟩
      change b * k + r < 3 ^ (j + h) ∧ (b * k + r) % b = r
      constructor
      · rw [pow_add]
        change b * k + r < b * 3 ^ h
        have hk' := Nat.mul_le_mul_left b hk
        have hr' : r < b := hr
        nlinarith only [hk', hr']
      · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  change ((Finset.range (3 ^ (j + h))).filter (fun n => n % b = r)).card = 3 ^ h
  simp [heq]

/-- A displacement obtained from two numerators gives an actual path from the translated input. -/
theorem positive_sibling {u v : Word} {x y d : ℕ}
    (hlen : u.length = v.length) (hcount : u.count true = v.count true)
    (hnum : numerator u = 3 ^ v.count true * d + numerator v)
    (hpath : runs u x y) : runs v (x + d) y := by
  have h := (runs_iff u x y).mp hpath
  rw [hlen, hcount, hnum] at h
  apply (runs_iff v (x + d) y).mpr
  linear_combination h

/-- Cost of the gaps following a point in a sorted ternary residue class. -/
def clippedGaps (cap prev : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => min cap (x - prev) + clippedGaps cap x xs

def increasingFrom (prev : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => prev ≤ x ∧ increasingFrom x xs

def lastFrom {α : Type*} (prev : α) : List α → α
  | [] => prev
  | x :: xs => lastFrom x xs

theorem gap_charge (cap prev : ℕ) (xs : List ℕ) (h : increasingFrom prev xs) :
    prev + clippedGaps cap prev xs ≤ lastFrom prev xs := by
  induction xs generalizing prev with
  | nil => simp [clippedGaps, lastFrom]
  | cons x xs ih =>
    obtain ⟨hp, ht⟩ := h
    have bound := ih x ht
    simp only [clippedGaps, lastFrom]
    omega

/-- Binomial tilt for suffixes with at least h odd symbols. -/
theorem suffix_binomial_tilt (l h : ℕ) :
    5 ^ h * (∑ j ∈ Finset.range (l + 1),
      if h ≤ j then 3 ^ (l - j) * l.choose j else 0) ≤ 8 ^ l := by
  rw [Finset.mul_sum, show (8 : ℕ) = 5 + 3 by decide, add_pow]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · calc
      5 ^ h * (3 ^ (l - j) * l.choose j)
          ≤ 5 ^ j * (3 ^ (l - j) * l.choose j) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
      _ = _ := by simp only [Nat.cast_id]; ring
  · simp

theorem geometric_rates : 3 ^ 5 < (2 : ℕ) ^ 8 ∧ 8 ^ 8 < (3 : ℕ) ^ 8 * 5 ^ 5 := by
  decide

/-- Average the suffix envelopes over all residues before summing the suffix lengths.
The exceptional residues at different lengths may overlap arbitrarily. -/
theorem average_suffix_envelope {R L : Type*} [DecidableEq R]
    (residues : Finset R) (lengths : Finset L) (peak : R → ℝ) (ratio : R → L → ℝ)
    (exceptional : L → Finset R) (small tail : L → ℝ)
    (hpeak : ∀ r ∈ residues, 3 * peak r ≤ ∑ l ∈ lengths, ratio r l)
    (hratio : ∀ r ∈ residues, ∀ l ∈ lengths,
      ratio r l ≤ small l + if r ∈ exceptional l then (1 : ℝ) else 0)
    (hcount : ∀ l ∈ lengths,
      (((residues.filter (· ∈ exceptional l)).card : ℕ) : ℝ) ≤ residues.card * tail l) :
    3 * (∑ r ∈ residues, peak r) ≤ residues.card * ∑ l ∈ lengths, (small l + tail l) := by
  calc
    3 * (∑ r ∈ residues, peak r) ≤ ∑ r ∈ residues, ∑ l ∈ lengths, ratio r l := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpeak
    _ = ∑ l ∈ lengths, ∑ r ∈ residues, ratio r l := Finset.sum_comm
    _ ≤ ∑ l ∈ lengths, (residues.card : ℝ) * (small l + tail l) := by
      apply Finset.sum_le_sum
      intro l hl
      calc
        ∑ r ∈ residues, ratio r l ≤
            ∑ r ∈ residues, (small l + if r ∈ exceptional l then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun r hr => hratio r hr l hl
        _ = residues.card * small l + ((residues.filter (· ∈ exceptional l)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp
        _ ≤ _ := by rw [mul_add]; linarith [hcount l hl]
    _ = _ := (Finset.mul_sum ..).symm

/-- The common source coordinate cancels when two affine paths are put at the lower slope. -/
theorem offset_bound (s h x i j a b D : ℝ) (hs : 0 ≤ s) (hh : 1 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |j - i| ≤ D) :
    |(s * h * (x + j) + b) / h - (s * (x + i) + a)| ≤ s * D + a + b := by
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hc : (s * h * (x + j) + b) / h - (s * (x + i) + a) =
      s * (j - i) + b / h - a := by field_simp; ring
  rw [hc]
  have hd' := abs_le.mp hd
  have h1 := mul_le_mul_of_nonneg_left hd'.1 hs
  have h2 := mul_le_mul_of_nonneg_left hd'.2 hs
  have h3 : 0 ≤ b / h := div_nonneg hb hp.le
  have h4 : b / h ≤ b := (div_le_iff₀ hp).mpr (by nlinarith)
  apply abs_le.mpr
  constructor <;> nlinarith

/-- A chain sorted by counts pays only the total count range and at most two endpoint costs. -/
def chainCost (prev : ℕ × ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | x :: xs => (1 + (x.1 : ℝ) - prev.1 + prev.2 + x.2) + chainCost x xs

theorem chain_charge (p : ℕ × ℝ) (xs : List (ℕ × ℝ)) :
    chainCost p xs = (xs.length : ℝ) + ((lastFrom p xs).1 : ℝ) - p.1 +
      p.2 + 2 * (xs.map Prod.snd).sum - (lastFrom p xs).2 := by
  induction xs generalizing p with
  | nil => simp [chainCost, lastFrom]
  | cons x xs ih =>
    simp [chainCost, lastFrom, ih]
    ring

/-- A rational numerical contraction for a single representative's square-root weight. -/
theorem mean_sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (x / 2) + Real.sqrt ((3 * x + 1) / 2)) / 2 ≤
      (97 / 100 : ℝ) * Real.sqrt x + 1 := by
  have ht := Real.sq_sqrt hx
  have hr := Real.sq_sqrt (show 0 ≤ x / 2 by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ (3 * x + 1) / 2 by positivity)
  have h1 : Real.sqrt (x / 2) ≤ (71/100 : ℝ) * Real.sqrt x := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [ht, hr, hx]
  have h2 : Real.sqrt ((3 * x + 1) / 2) ≤ (123/100 : ℝ) * Real.sqrt x + 1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [ht, hs, hx, Real.sqrt_nonneg x]
  linarith

end CollatzBlockFusion
