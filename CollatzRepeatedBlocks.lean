import Mathlib.Data.List.Count
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated blocks in a Collatz cycle

A bit records one step of the shortcut map. A false bit halves an even integer.
A true bit sends an odd integer x to (3*x+1)/2. The bits are in time order.
The theorem `repeated_prefix_forces_tail` allows the tail to have arbitrary
internal weights. Only its total length and number of true bits are prescribed.

The proof compares a candidate period with the completely repeated word.
The homogeneous geometric sum divides the difference of their tail numerators.
Once the modulus exceeds both numerators, their parity bits agree successively.

Halbeisen and Hungerbühler give the classical parity-word affine formula.
https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf

A related repeated-block result assumes equal weight in every aligned block.
https://rstation.ai/problems/collatz/papers/270

The final numerical comparison addresses the proposal in Left to Solve note 1055244.
https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt
-/

namespace CollatzRepeatedBlocks

abbrev Word := List Bool

def numerator : Word → ℕ
  | [] => 0
  | false :: w => 2 * numerator w
  | true :: w => 3 ^ w.count true + 2 * numerator w

/-- Exact execution. The displayed equations also force the indicated parity. -/
def Follows : Word → ℕ → ℕ → Prop
  | [], x, y => x = y
  | false :: w, x, y => ∃ z, 2 * z = x ∧ Follows w z y
  | true :: w, x, y => ∃ z, 2 * z = 3 * x + 1 ∧ Follows w z y

theorem affine {w : Word} {x y : ℕ} (h : Follows w x y) :
    2 ^ w.length * y = 3 ^ w.count true * x + numerator w := by
  induction w generalizing x with
  | nil => simpa [Follows, numerator] using h.symm
  | cons bit w ih =>
    cases bit <;> obtain ⟨z, hz, hw⟩ := h
    · have hi := ih hw
      simp [numerator, pow_succ]
      linear_combination 2 * hi + 3 ^ w.count true * hz
    · have hi := ih hw
      simp [numerator, pow_succ]
      linear_combination 2 * hi + 3 ^ w.count true * hz

theorem numerator_append (u v : Word) :
    numerator (u ++ v) = 3 ^ v.count true * numerator u + 2 ^ u.length * numerator v := by
  induction u with
  | nil => simp [numerator]
  | cons bit u ih =>
    cases bit <;> simp [numerator, ih, pow_succ, pow_add] <;> ring

theorem counts_length (w : Word) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons bit w ih => cases bit <;> simp at * <;> omega

theorem numerator_bound (w : Word) :
    numerator w + 2 ^ w.length ≤ 2 ^ w.count false * 3 ^ w.count true := by
  induction w with
  | nil => simp [numerator]
  | cons bit w ih =>
    cases bit
    · simp [numerator, pow_succ]
      linarith
    · have h := Nat.mul_le_mul_right (3 ^ w.count true) (Nat.one_le_two_pow (n := w.count false))
      simp [numerator, pow_succ]
      nlinarith

theorem numerator_injective {u v : Word} (hlen : u.length = v.length)
    (hwt : u.count true = v.count true) (hn : numerator u = numerator v) : u = v := by
  induction u generalizing v with
  | nil => simpa using hlen.symm
  | cons bit u ih =>
    cases v with
    | nil => simp at hlen
    | cons bit' v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hu : Odd (3 ^ u.count true : ℕ) := (show Odd (3 : ℕ) by decide).pow
      have hv : Odd (3 ^ v.count true : ℕ) := (show Odd (3 : ℕ) by decide).pow
      obtain ⟨j, hj⟩ := hu
      obtain ⟨k, hk⟩ := hv
      cases bit <;> cases bit' <;> simp [numerator] at hwt hn ⊢
      · exact ih hlen hwt (by omega)
      · omega
      · omega
      · exact ih hlen hwt (by rw [hwt] at hn; omega)

def copies (u : Word) : ℕ → Word
  | 0 => []
  | n + 1 => u ++ copies u n

@[simp] theorem copies_length (u : Word) (n : ℕ) :
    (copies u n).length = n * u.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem copies_count (u : Word) (n : ℕ) (b : Bool) :
    (copies u n).count b = n * u.count b := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem copies_add (u : Word) (p t : ℕ) :
    copies u (p + t) = copies u p ++ copies u t := by
  induction p with
  | zero => simp [copies]
  | succ p ih => simp [Nat.succ_add, copies, ih, List.append_assoc]

/-- The homogeneous geometric sum with n terms. -/
def geom (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b ^ n + a * geom a b n

theorem numerator_copies (u : Word) (n : ℕ) :
    numerator (copies u n) = geom (2 ^ u.length) (3 ^ u.count true) n * numerator u := by
  induction n with
  | zero => simp [copies, geom, numerator]
  | succ n ih =>
    simp only [copies, numerator_append, copies_count, ih, geom, ← pow_mul]
    rw [Nat.mul_comm n (u.count true)]
    ring

theorem geom_identity (a b n : ℕ) :
    a ^ n + b * geom a b n = b ^ n + a * geom a b n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, pow_succ]
    linear_combination a * ih

theorem geom_term (a b s t : ℕ) :
    a ^ t * b ^ s ≤ geom a b (s + 1 + t) := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [Nat.add_succ (s + 1) t, geom, pow_succ]
    calc
      a ^ t * a * b ^ s = a * (a ^ t * b ^ s) := by ring
      _ ≤ a * geom a b (s + 1 + t) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.le_add_left _ _

private theorem capacity (u v : Word) (s t : ℕ)
    (hlen : v.length = t * u.length) (hwt : v.count true = t * u.count true)
    (hcut : 3 ^ t ≤ 2 ^ t * 3 ^ s) :
    2 ^ v.count false * 3 ^ v.count true ≤ (2 ^ u.length) ^ t * (3 ^ u.count true) ^ s := by
  have base := Nat.pow_le_pow_left hcut (u.count true)
  have scaled : 3 ^ v.count true ≤ 2 ^ v.count true * (3 ^ u.count true) ^ s := by
    simpa only [hwt, mul_pow, ← pow_mul, Nat.mul_comm s (u.count true)] using base
  calc
    _ ≤ 2 ^ v.count false * (2 ^ v.count true * (3 ^ u.count true) ^ s) :=
      Nat.mul_le_mul_left _ scaled
    _ = _ := by rw [← mul_assoc, ← pow_add, counts_length, hlen, Nat.mul_comm t u.length, pow_mul]

/-- A closed integer trajectory whose prefix consists of s+1 identical blocks
has the completely repeated tail whenever 3^t ≤ 2^t * 3^s. -/
theorem repeated_prefix_forces_tail (u v : Word) (s t x : ℕ) (hu : u ≠ [])
    (hlen : v.length = t * u.length) (hwt : v.count true = t * u.count true)
    (hcut : 3 ^ t ≤ 2 ^ t * 3 ^ s) (hcycle : Follows (copies u (s+1) ++ v) x x) :
    v = copies u t := by
  let a := 2 ^ u.length
  let b := 3 ^ u.count true
  let m := s + 1 + t
  let G := geom a b m
  have clen : (copies u (s+1) ++ v).length = u.length * m := by
    simp [m, hlen]
    ring
  have cwt : (copies u (s+1) ++ v).count true = u.count true * m := by
    simp [m, hwt]
    ring
  have closed : a ^ m * x = b ^ m * x + numerator (copies u (s+1) ++ v) := by
    simpa only [clen, cwt, pow_mul, a, b] using affine hcycle
  have hmul : a ^ m ≡ b ^ m [MOD G] := by
    have hi := congrArg (fun z => z % G) (geom_identity a b m)
    simpa [Nat.ModEq, ← show geom a b m = G from rfl, Nat.add_mod] using hi
  have cycle_mod : numerator (copies u (s+1) ++ v) ≡ 0 [MOD G] := by
    apply Nat.ModEq.add_left_cancel' (b ^ m * x)
    simpa only [Nat.add_zero, ← closed] using hmul.mul_right x
  have ref_mod : numerator (copies u (s+1) ++ copies u t) ≡ 0 [MOD G] := by
    rw [← copies_add, numerator_copies]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have both := cycle_mod.trans ref_mod.symm
  simp only [numerator_append, copies_count, hwt] at both
  have common := Nat.ModEq.add_left_cancel' _ both
  have heven : Even a := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hu).ne'
    simp [a, hd, pow_succ]
  have hodd : Odd G := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by dsimp [m]; omega)
    rw [show G = geom a b m from rfl, hj, geom]
    have hb : Odd b := (show Odd (3 : ℕ) by decide).pow
    exact hb.pow.add_even (heven.mul_right _)
  have clean : numerator v ≡ numerator (copies u t) [MOD G] :=
    Nat.ModEq.cancel_left_of_coprime (hodd.coprime_two_right.pow_right _) common
  have below (w : Word) (hl : w.length = t * u.length) (hw : w.count true = t * u.count true) :
      numerator w < G := by
    have hpos : 0 < 2 ^ w.length := by positivity
    exact (show numerator w < 2 ^ w.count false * 3 ^ w.count true by
      have := numerator_bound w; omega).trans_le
      ((capacity u w s t hl hw hcut).trans (geom_term a b s t))
  exact numerator_injective (by simpa using hlen) (by simpa using hwt)
    (clean.eq_of_lt_of_lt (below v hlen hwt) (below (copies u t) (by simp) (by simp)))

/-- Three copies at the start force five more when the combined counts match. -/
theorem three_copies_force_five (u v : Word) (x : ℕ) (hu : u ≠ [])
    (hlen : v.length = 5 * u.length) (hwt : v.count true = 5 * u.count true)
    (hcycle : Follows (copies u 3 ++ v) x x) : v = copies u 5 :=
  repeated_prefix_forces_tail u v 2 5 x hu hlen hwt (by decide) hcycle

/-- Build a shortcut parity word from positive odd-to-odd halving counts. -/
def valuationBits : List ℕ → Word
  | [] => []
  | e :: es => true :: (List.replicate (e-1) false ++ valuationBits es)

/-- The full valuation words include the terminal 1 in Left to Solve note 1055244. -/
theorem front_loaded_comparison :
    let u := valuationBits (9 :: List.replicate 10 1)
    let v := valuationBits [2,1,5,1,1,3,2,1,1,1,1]
    let D := 2 ^ u.length - 3 ^ u.count true
    u.length = 19 ∧ u.count true = 11 ∧ v.length = u.length ∧ v.count true = u.count true ∧
    D = 347141 ∧ numerator u % D = 260864 ∧ numerator v % D = 1 ∧
    min (numerator u % D) (D - numerator u % D) = 86277 := by decide

end CollatzRepeatedBlocks
