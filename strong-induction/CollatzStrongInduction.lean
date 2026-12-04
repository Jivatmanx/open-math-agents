import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite-cutoff strong induction for the positive Collatz problem

`through_iff` is an equivalence for every cutoff. Its right side is a remaining
mathematical hypothesis, not a proved coverage statement. All path identities
use the ordinary 3n+1 map; a tripling followed by its first halving is frequently
used as a pair of ordinary steps.
-/
namespace CollatzStrongInduction

def C (n : ℕ) : ℕ := if n%2=0 then n/2 else 3*n+1

def run : ℕ → ℕ → ℕ
  | 0, n => n
  | t+1, n => run t (C n)

def Good (n : ℕ) : Prop := ∃ t, run t n = 1

theorem good_one : Good 1 := ⟨0,rfl⟩

theorem good_step (n : ℕ) : Good n ↔ Good (C n) := by
  constructor
  · rintro ⟨t,ht⟩
    cases t with
    | zero =>
      change n=1 at ht
      subst n
      exact ⟨2,by decide⟩
    | succ t => exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t+1,ht⟩

theorem even_step (n : ℕ) : Good (2*n) ↔ Good n := by
  simpa [C] using good_step (2*n)

theorem odd_step (n : ℕ) (hn : n%2=1) : Good n ↔ Good (3*n+1) := by
  simpa [C,hn] using good_step n

theorem odd_pair (v : ℕ) : Good (2*v+1) ↔ Good (3*v+2) := by
  have h := odd_step (2*v+1) (by omega)
  rw [show 3*(2*v+1)+1=2*(3*v+2) by ring] at h
  exact h.trans (even_step _)

theorem four_plus (v : ℕ) : Good (4*v+1) ↔ Good (3*v+1) := by
  have h := odd_pair (2*v)
  rw [show 2*(2*v)+1=4*v+1 by ring, show 3*(2*v)+2=2*(3*v+1) by ring] at h
  exact h.trans (even_step _)

private theorem minus_step (v : ℕ) (hv : 0<v) : Good (2*v-1) ↔ Good (3*v-1) := by
  have h := odd_pair (v-1)
  simpa only [show 2*(v-1)+1=2*v-1 by omega, show 3*(v-1)+2=3*v-1 by omega] using h

theorem odd_run (a u : ℕ) (hu : 0<u) : Good (2^a*u-1) ↔ Good (3^a*u-1) := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
    have h := minus_step (2^a*u) (by positivity)
    have h1 : 2^(a+1)*u=2*(2^a*u) := by rw [pow_succ]; ring
    have h2 : 3*(2^a*u)=2^a*(3*u) := by ring
    have h3 : 3^(a+1)*u=3^a*(3*u) := by rw [pow_succ]; ring
    rw [h1,h3]
    rw [h2] at h
    exact h.trans (ih (3*u) (by positivity))

theorem paired_halvings (s v : ℕ) : Good (4^s*v+1) ↔ Good (3^s*v+1) := by
  induction s generalizing v with
  | zero => simp
  | succ s ih =>
    rw [show 4^(s+1)*v=4*(4^s*v) by rw [pow_succ]; ring]
    apply (four_plus _).trans
    simpa only [show 3*(4^s*v)=4^s*(3*v) by ring,
      show 3^(s+1)*v=3^s*(3*v) by rw [pow_succ]; ring] using ih (3*v)

def start (k u : ℕ) := 2^(k+1)*u-1
def halfStart (k u : ℕ) := 2^k*u-1

theorem easy_run {k u z : ℕ} (hu : 0<u) (h : 3^k*u=4*z+3) :
    Good (start k u) ↔ Good (halfStart k u) := by
  have hn := odd_run (k+1) u hu
  have hm := odd_run k u hu
  have he : 3^(k+1)*u=3*(3^k*u) := by rw [pow_succ]; ring
  rw [he,h,show 3*(4*z+3)-1=2*(2*(3*z+2)) by omega] at hn
  rw [h,show 4*z+3-1=2*(2*z+1) by omega] at hm
  exact ((hn.trans (even_step _)).trans (even_step _)).trans
    ((hm.trans (even_step _)).trans (odd_pair z)).symm

theorem remaining_run {k u z : ℕ} (hu : 0<u) (h : 3^k*u=4*z+1) :
    (Good (start k u) ↔ Good (9*z+2)) ∧ (Good (halfStart k u) ↔ Good z) := by
  have hn := odd_run (k+1) u hu
  have hm := odd_run k u hu
  have he : 3^(k+1)*u=3*(3^k*u) := by rw [pow_succ]; ring
  rw [he,h,show 3*(4*z+1)-1=2*(2*(3*z)+1) by omega] at hn
  rw [h,show 4*z+1-1=2*(2*z) by omega] at hm
  have hn' := (hn.trans (even_step _)).trans (odd_pair (3*z))
  rw [show 3*(3*z)+2=9*z+2 by ring] at hn'
  exact ⟨hn', (hm.trans (even_step _)).trans (even_step _)⟩

theorem reverse_nine (t : ℕ) : Good (8*t+3) ↔ Good (9*t+4) := by
  have h := odd_pair (4*t+1)
  rw [show 2*(4*t+1)+1=8*t+3 by ring, show 3*(4*t+1)+2=12*t+5 by ring] at h
  have h' := four_plus (3*t+1)
  rw [show 4*(3*t+1)+1=12*t+5 by ring, show 3*(3*t+1)+1=9*t+4 by ring] at h'
  exact h.trans h'

def Through (B : ℕ) : Prop := ∀ n, 0<n → n≤B → Good n

/-- The last line is the sole dynamical obligation in this finite test. -/
def Transfers (B : ℕ) : Prop :=
  ∀ k u z : ℕ, 1≤k → u%2=1 → u%3≠0 → 3^k*u=4*z+1 →
    (start k u)%9≠4 → start k u≤B → Good z → Good (9*z+2)

private theorem endpoints {k u : ℕ} (hk : 1≤k) (hu : 0<u) :
    0<halfStart k u ∧ halfStart k u<start k u := by
  have h2 : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have hp : 2≤2^k*u := h2.trans (by simpa using Nat.mul_le_mul_left (2^k) hu)
  have h4 : 2^(k+1)*u=2*(2^k*u) := by rw [pow_succ]; ring
  unfold start halfStart
  omega

theorem through_iff (B : ℕ) : Through B ↔ Transfers B := by
  constructor
  · intro hab k u z hk hu _ he _ hB _
    have hp := endpoints hk (show 0<u by omega)
    exact ((remaining_run (by omega) he).1).mp (hab _ (by omega) hB)
  · intro hres n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hB
      have smaller (x : ℕ) (hx : 0<x) (hl : x<n) : Good x := ih x hl hx (by omega)
      by_cases h1 : n=1
      · simpa [h1] using good_one
      by_cases h2 : n%2=0
      · exact (show n=2*(n/2) by omega) ▸ (even_step _).mpr (smaller (n/2) (by omega) (by omega))
      by_cases h4 : n%4=1
      · have h := (four_plus (n/4)).mpr (smaller _ (by omega) (by omega))
        rwa [show 4*(n/4)+1=n by omega] at h
      by_cases h3 : n%3=2
      · have h := (odd_pair (n/3)).mp (smaller _ (by omega) (by omega))
        rwa [show 3*(n/3)+2=n by omega] at h
      by_cases h9 : n%9=4
      · have h := (reverse_nine (n/9)).mp (smaller _ (by omega) (by omega))
        rwa [show 9*(n/9)+4=n by omega] at h
      obtain ⟨s,u,huo,hu⟩ := Nat.exists_eq_two_pow_mul_odd (n := (n+1)/4) (by omega)
      obtain ⟨t,ht⟩ := huo
      have hu2 : u%2=1 := by omega
      have hupos : 0<u := by omega
      let k := s+1
      have hk : 1≤k := by dsimp [k]; omega
      have hk2 : 2^(k+1)*u=4*(2^s*u) := by dsimp only [k]; rw [pow_succ, pow_succ]; ring
      have hn' : n=start k u := by unfold start; rw [hk2]; omega
      have hu3 : u%3≠0 := by
        intro hh
        have hv : u=3*(u/3) := by omega
        have hmul : 2^s*u=3*(2^s*(u/3)) := by nth_rw 1 [hv]; ring
        omega
      have hm := endpoints hk hupos
      have hgood := smaller (halfStart k u) hm.1 (hn' ▸ hm.2)
      have hpow : Odd (3^k : ℕ) := (show Odd (3:ℕ) by decide).pow
      have hodd : Odd (3^k*u) := hpow.mul ⟨t,ht⟩
      obtain ⟨v,hv⟩ := hodd
      let z := (3^k*u)/4
      by_cases ha : 3^k*u=4*z+3
      · exact hn' ▸ (easy_run hupos ha).mpr hgood
      have he : 3^k*u=4*z+1 := by dsimp [z] at *; omega
      have hf := remaining_run hupos he
      exact hn' ▸ hf.1.mpr (hres k u z hk hu2 hu3 he (hn' ▸ h9) (hn' ▸ hB) (hf.2.mp hgood))

theorem transfer_residue {k u z : ℕ} (hk : 1≤k) (he : 3^k*u=4*z+1) : z%3=2 := by
  have hd : 3 ∣ 3^k*u := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) u
  omega

theorem all_iff_directed : (∀ n, 0<n → Good n) ↔
    (∀ z, z%3=2 → Good z → Good (9*z+2)) := by
  constructor
  · intro all z _ _; exact all _ (by omega)
  · intro tx n hn
    apply (through_iff n).mpr _ n hn (le_refl _)
    intro k u z hk _ _ he _ _ hz
    exact tx z (transfer_residue hk he) hz

/-- The smaller partner obtained if the binary valuation of z is odd. -/
theorem even_index_odd_exponent (s w : ℕ) (hw : Odd w) :
    Good (9*(2*4^s*w)+2) ↔ Good (3^(s+1)*w) := by
  have hp := paired_halvings s (9*w)
  have h1 : 9*(2*4^s*w)+2=2*(4^s*(9*w)+1) := by ring
  have h2 : 3*(3^(s+1)*w)+1=3^s*(9*w)+1 := by rw [pow_succ]; ring
  have hpow : Odd (3^(s+1) : ℕ) := (show Odd (3:ℕ) by decide).pow
  obtain ⟨t,ht⟩ := hpow.mul hw
  have h := odd_step (3^(s+1)*w) (by omega)
  rw [h2] at h
  rw [h1]
  exact ((even_step _).trans hp).trans h.symm

/-- For positive even binary valuation the displayed smaller-state test uses two
halvings per pair in the original forward orbit. -/
theorem even_index_even_exponent (s w : ℕ) :
    Good (9*(4^(s+1)*w)+2) ↔ Good (2*3^(s+2)*w+1) := by
  have h1 : 9*(4^(s+1)*w)+2=2*(4^s*(18*w)+1) := by rw [pow_succ]; ring
  have h2 : 3^s*(18*w)+1=2*3^(s+2)*w+1 := by rw [pow_add]; ring
  rw [h1,←h2]
  exact (even_step _).trans (paired_halvings s _)

/-- A binary valuation test that is sufficient to produce an actual smaller
start at the original induction scale. -/
def Reducible (k z : ℕ) : Prop :=
    (∃ s w, Odd w ∧ z=2*4^s*w ∧ 3^(k+s) ≤ 3*(2^k*4^s)) ∨
    (∃ s w, Odd w ∧ z=4^(s+1)*w ∧ 3^(k+s) ≤ 2^k*4^s)

theorem smaller_from_test {k u z : ℕ} (hu : 0<u) (he : 3^k*u=4*z+1)
    (red : Reducible k z) :
    ∃ m, 0<m ∧ m<start k u ∧ (Good (start k u) ↔ Good m) := by
  have hf := (remaining_run hu he).1
  have hsize {m : ℕ} (h : 3^k*(m+1)<2^(k+1)*(3^k*u)) : m<start k u := by
    have eq : 2^(k+1)*(3^k*u)=3^k*(2^(k+1)*u) := by ring
    rw [eq] at h
    have hl : m+1<2^(k+1)*u := Nat.lt_of_mul_lt_mul_left h
    unfold start; omega
  rcases red with ⟨s,w,hw,hz,ht⟩ | ⟨s,w,hw,hz,ht⟩
  · have hwpos : 0<w := by obtain ⟨i,hi⟩ := hw; omega
    have h0 : 3^k ≤ 3^k*(3^s*w) := by
      have hpos : 0<3^s*w := by positivity
      simpa using Nat.mul_le_mul_left (3^k) hpos
    rw [pow_add] at ht
    refine ⟨3^(s+1)*w, by positivity, hsize ?_, ?_⟩
    · rw [he,hz,pow_succ 3 s,pow_succ 2 k]
      nlinarith only [Nat.mul_le_mul_right w ht,h0,
        show 0<2^k*4^s*w by positivity, show 0<2^k by positivity]
    · rw [hz] at hf
      exact hf.trans (even_index_odd_exponent s w hw)
  · have hwpos : 0<w := by obtain ⟨i,hi⟩ := hw; omega
    have h0 : 3^k ≤ 3^k*(3^s*w) := by
      have hpos : 0<3^s*w := by positivity
      simpa using Nat.mul_le_mul_left (3^k) hpos
    rw [pow_add] at ht
    refine ⟨2*3^(s+2)*w+1, by positivity, hsize ?_, ?_⟩
    · rw [he,hz,pow_add 3 s 2,pow_succ 4 s,pow_succ 2 k]
      nlinarith only [Nat.mul_le_mul_right w ht,h0,
        show 0<2^k*4^s*w by positivity, show 0<2^k by positivity]
    · rw [hz] at hf
      exact hf.trans (even_index_even_exponent s w)

def FilteredTransfers (B : ℕ) : Prop :=
  ∀ k u z : ℕ, 1≤k → u%2=1 → u%3≠0 → 3^k*u=4*z+1 →
    (start k u)%9≠4 → start k u≤B → ¬ Reducible k z → Good z → Good (9*z+2)

theorem filtered_through_iff (B : ℕ) : Through B ↔ FilteredTransfers B := by
  constructor
  · intro done k u z hk hu3 h3 he h9 hn _ hz
    exact (through_iff B).mp done k u z hk hu3 h3 he h9 hn hz
  · intro rest n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hB
      apply (through_iff n).mpr _ n hn (le_refl _)
      intro k u z hk hu h3 he h9 hle hz
      by_cases hr : Reducible k z
      · obtain ⟨m,hm,hm',hg⟩ := smaller_from_test (by omega) he hr
        have good := ih m (by omega) hm (by omega)
        exact (remaining_run (by omega) he).1.mp (hg.mpr good)
      · exact rest k u z hk hu h3 he h9 (by omega) hr hz

private theorem length_bound (s : ℕ) : (2*s+3)*9^s ≤ 3*16^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have h : (2*(s+1)+3)*9 ≤ (2*s+3)*16 := by omega
    rw [pow_succ 9 s, pow_succ 16 s]
    nlinarith only [Nat.mul_le_mul_right (9^s) h, ih]

private theorem ternary_bound (r s u : ℕ) (he : 3^(r+1)*u=4*(2*4^s)+1) :
    3^r ≤ 2*s+3 := by
  let M := 3^(r+1)
  have hmod : (4*(2*4^s)+1) ≡ 0 [MOD M] := by
    exact Nat.modEq_zero_iff_dvd.mpr ⟨u, he.symm⟩
  have hcast := (ZMod.natCast_eq_natCast_iff ..).mpr hmod
  push_cast at hcast
  have hneg : 8*(4:ZMod M)^s = -1 := by
    apply eq_neg_of_add_eq_zero_left
    convert hcast using 1
    ring
  have hpow : (4:ZMod M)^(2*s+3)=1 := by
    calc
      _ = (8*(4:ZMod M)^s)^2 := by rw [pow_add, Nat.mul_comm 2 s, pow_mul]; ring
      _ = 1 := by rw [hneg]; ring
  have horder : orderOf (4:ZMod M)=3^r := by
    convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) r using 1
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [horder] at hd
  exact Nat.le_of_dvd (by omega) hd

/-- When the live parameter is a power of two, the induction closes for all
exponents. This proof uses the size of the original input, not convergence of
the whole family of powers of three. -/
theorem powers_of_two_close {k s u : ℕ} (hk : 1≤k) (he : 3^k*u=4*(2*4^s)+1) :
    Reducible k (2*4^s) := by
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
  have hval := ternary_bound r s u he
  have ha : 3^(r+1)≤3*(2*s+3) := by
    rw [pow_succ]; omega
  have hb := Nat.pow_le_pow_left (show 3≤2^2 by decide) (r+1)
  have hc := Nat.mul_le_mul ha hb
  have hl := length_bound s
  have hbig := Nat.mul_le_mul_right (9^s) hc
  have hright := Nat.mul_le_mul_left (3*(2^2)^(r+1)) hl
  have hnorm : (3^((r+1)+s))^2 ≤ (3*(2^(r+1)*4^s))^2 := by
    rw [pow_add, mul_pow (3^(r+1)) (3^s) 2]
    have h9 : (3^s)^2 = 9^s := by rw [←pow_mul, Nat.mul_comm, pow_mul]; rfl
    have h16 : (4^s)^2 = 16^s := by rw [←pow_mul, Nat.mul_comm, pow_mul]; rfl
    have h4 : (2^(r+1))^2 = (2^2)^(r+1) := by rw [←pow_mul, Nat.mul_comm, pow_mul]
    rw [mul_pow 3 (2^(r+1)*4^s) 2, mul_pow (2^(r+1)) (4^s) 2, h9, h16, h4]
    nlinarith only [hbig,hright]
  have hbudget := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp hnorm
  exact Or.inl ⟨s,1,by decide,by simp,hbudget⟩

theorem large_binary_budget (k s : ℕ) (hs : 2*k≤s) : 3^(k+s)≤2^k*4^s := by
  let d := s-2*k
  have he : s=2*k+d := by dsimp [d]; omega
  have hpow := Nat.pow_le_pow_left (show 3^3 ≤ 2*4^2 by decide) k
  have hprod := Nat.mul_le_mul hpow (Nat.pow_le_pow_left (show 3≤4 by decide) d)
  calc
    3^(k+s) = (3^3)^k*3^d := by rw [show k+s=3*k+d by omega,pow_add,pow_mul]
    _ ≤ (2*4^2)^k*4^d := hprod
    _ = 2^k*4^s := by rw [he,mul_pow,pow_add 4 (2*k) d,pow_mul]; ring

theorem odd_sibling (w : ℕ) (hw : w%2=1) : Good (4*w+1) ↔ Good w :=
  (four_plus w).trans (odd_step w hw).symm

/-- An unbounded family genuinely remains in the arithmetic domain of the
directed test. This asserts no failure of Collatz on that family. -/
theorem remaining_family (j : ℕ) :
    ∃ z, 3^(2*j+1)*7=4*z+1 ∧ z%2=1 ∧ ¬ Reducible (2*j+1) z ∧
      (start (2*j+1) 7)%3=0 ∧
      (Good (halfStart (2*j+1) 7) ↔ Good (7*3^(2*j+1))) ∧
      (Good (start (2*j+1) 7) ↔ Good (7*3^(2*j+3))) := by
  let X := 3^(2*j+1)*7
  have h8 := Nat.ModEq.mul_right 21 (Nat.ModEq.pow j (by decide : 3^2 ≡ 1 [MOD 8]))
  have hX : X=(3^2)^j*21 := by dsimp [X]; rw [pow_succ,pow_mul]; ring
  have hx : X%8=5 := by simpa [hX,Nat.ModEq] using h8
  let z := X/4
  have he : X=4*z+1 := by dsimp [z]; omega
  have ho : z%2=1 := by dsimp [z]; omega
  have hunit := Nat.ModEq.mul_right 28 (Nat.ModEq.pow j (by decide : 2^2 ≡ 1 [MOD 3]))
  have hfactor : 2^((2*j+1)+1)*7=(2^2)^j*28 := by rw [pow_succ,pow_succ,pow_mul]; ring
  have hm : (2^((2*j+1)+1)*7)%3=1 := by simpa [hfactor,Nat.ModEq] using hunit
  have hboth := remaining_run (u:=7) (k:=2*j+1) (by decide) he
  refine ⟨z,he,ho,?_,?_,?_,?_⟩
  · rintro (⟨s,w,_,hz,_⟩ | ⟨s,w,_,hz,_⟩)
    · have h : z=2*(4^s*w) := by rw [hz]; ring
      omega
    · have h : z=4*(4^s*w) := by rw [hz,pow_succ]; ring
      omega
  · unfold start
    have hpos : 0<2^((2*j+1)+1)*7 := by positivity
    omega
  · have h := hboth.2.trans (odd_sibling z ho).symm
    change 3^(2*j+1)*7=4*z+1 at he
    rwa [←he,Nat.mul_comm (3^(2*j+1)) 7] at h
  · have h := hboth.1.trans (odd_sibling (9*z+2) (by omega)).symm
    have heq : 4*(9*z+2)+1=7*3^(2*j+3) := by
      calc
        4*(9*z+2)+1=9*X := by rw [he]; ring
        _ = _ := by dsimp [X]; rw [show 2*j+3=(2*j+1)+2 by omega,pow_add 3 (2*j+1) 2]; ring
    rwa [heq] at h

def shortcut (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2

def landing : ℕ → ℕ → ℕ
  | 0,x => x
  | t+1,x => landing t (shortcut x)

def oddCount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,x => x%2 + oddCount t (shortcut x)

theorem shortcut_good (x : ℕ) : Good x ↔ Good (shortcut x) := by
  by_cases he : x%2=0
  · simpa [C,shortcut,he] using good_step x
  · have h := odd_pair (x/2)
    rw [show 2*(x/2)+1=x by omega, show 3*(x/2)+2=(3*x+1)/2 by omega] at h
    simpa [shortcut,he] using h

theorem landing_good (t x : ℕ) : Good x ↔ Good (landing t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact (shortcut_good x).trans (ih (shortcut x))

theorem landing_cylinder (t x z : ℕ) :
    landing t (x+2^t*z) = landing t x+3^(oddCount t x)*z := by
  induction t generalizing x z with
  | zero => simp [oddCount,landing]
  | succ t ih =>
    by_cases he : x%2=0
    · have h : x+2^(t+1)*z=2*(x/2+2^t*z) := by
        rw [pow_succ]; nlinarith [show 2*(x/2)=x by omega]
      simpa [landing,oddCount,h,shortcut,he] using ih (x/2) z
    · have ho : x%2=1 := by omega
      let u := (3*x+1)/2
      have hf : shortcut (x+2^(t+1)*z)=u+2^t*(3*z) := by
        have h : x+2^(t+1)*z=x+2*(2^t*z) := by rw [pow_succ]; ring
        rw [h,shortcut,if_neg (by omega)]
        dsimp [u]
        nlinarith [show (3*(x+2*(2^t*z))+1)/2=(3*x+1)/2+3*(2^t*z) by omega]
      have hg : oddCount (t+1) x=oddCount t u+1 := by simp [oddCount,shortcut,ho,u,Nat.add_comm]
      have hl : landing (t+1) x=landing t u := by simp [landing,shortcut,he,u]
      rw [hg,hl,landing,hf,ih,pow_succ 3 (oddCount t u),Nat.mul_assoc]

theorem cylinder (t x z : ℕ) :
    Good (x+2^t*z) ↔ Good (landing t x+3^(oddCount t x)*z) := by
  rw [←landing_cylinder]
  exact landing_good _ _

theorem nine_clock_meeting {x : ℕ} (hx : x%512=237) :
    landing 9 x = landing 9 (9*x) := by
  let z := x/512
  have hs : x=237+512*z := by dsimp [z]; omega
  have h1 := landing_cylinder 9 237 z
  have h2 := landing_cylinder 9 2133 (9*z)
  have ha : landing 9 237=38 ∧ oddCount 9 237=4 := by decide
  have hb : landing 9 2133=38 ∧ oddCount 9 2133=2 := by decide
  rw [ha.1,ha.2] at h1
  rw [hb.1,hb.2] at h2
  norm_num at h1 h2
  have he : 9*x=2133+512*(9*z) := by rw [hs]; ring
  have hc : 9*(9*z)=81*z := by ring
  rw [hc] at h2
  rw [hs] at he ⊢
  rw [he]
  exact h1.trans h2.symm

theorem nine_clock {x : ℕ} (hx : x%512=237) : Good x ↔ Good (9*x) := by
  exact (landing_good 9 x).trans ((nine_clock_meeting hx) ▸ (landing_good 9 (9*x)).symm)

/-- A genuine second inductive step within the unfiltered family.
For E(r)=7*4^r-1, E(8+64t) merges with the smaller E(7+64t). -/
theorem second_induction (t : ℕ) :
    Good (7*4^(8+64*t)-1) ↔ Good (7*4^(7+64*t)-1) := by
  let j := 6+64*t
  obtain ⟨_,_,_,_,_,_,hprev⟩ := remaining_family j
  obtain ⟨_,_,_,_,_,_,hcur⟩ := remaining_family (j+1)
  let x := 7*3^(2*j+3)
  have hm := Nat.ModEq.mul_left (7*3^15) (Nat.ModEq.pow t
      (by decide : 3^128 ≡ 1 [MOD 512]))
  have hx : x%512=237 := by
    have he : x=(7*3^15)*(3^128)^t := by
      dsimp only [x]; rw [show 2*j+3=15+128*t by dsimp [j]; omega,pow_add,pow_mul]; ring
    rw [he]
    simpa [Nat.ModEq] using hm
  have hp : start (2*j+1) 7=7*4^(7+64*t)-1 := by
    dsimp only [start,j]
    rw [show 2*(6+64*t)+1+1=2*(7+64*t) by omega,pow_mul]
    ring
  have hq : start (2*(j+1)+1) 7=7*4^(8+64*t)-1 := by
    dsimp only [start,j]
    rw [show 2*(6+64*t+1)+1+1=2*(8+64*t) by omega,pow_mul]
    ring
  have he : 7*3^(2*(j+1)+3)=9*x := by
    dsimp only [x]; rw [show 2*(j+1)+3=(2*j+3)+2 by omega,pow_add 3 (2*j+3) 2]; ring
  rw [hp] at hprev
  rw [hq,he] at hcur
  exact (hcur.trans (nine_clock hx).symm).trans hprev.symm

private theorem add_clock (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) ∧
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨hs,hg⟩ := ih (shortcut x)
    rw [Nat.succ_add]
    simp only [landing,oddCount,hs,hg,Nat.add_assoc]
    constructor <;> trivial

private theorem root_laps (m : ℕ) : landing (2*m) 1=1 ∧ oddCount (2*m) 1=m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := add_clock (2*m) 2 1
    rw [ih.1,ih.2] at h
    have h1 : landing 2 1=1 ∧ oddCount 2 1=1 := by decide
    rw [h1.1,h1.2] at h
    simpa only [show 2*(m+1)=2*m+2 by omega] using h

theorem path_growth (t x : ℕ) : 2^t*landing t x ≤ 4^(oddCount t x)*x := by
  induction t generalizing x with
  | zero => simp [oddCount,landing]
  | succ t ih =>
    have h1 : 2*shortcut x ≤ 4^(x%2)*x := by
      by_cases he : x%2=0
      · simp [shortcut,he]; omega
      · have ho : x%2=1 := by omega
        simp [shortcut,ho]; omega
    have h2 := ih (shortcut x)
    rw [landing,oddCount,pow_succ 2 t,pow_add 4]
    calc
      _ = 2*(2^t*landing t (shortcut x)) := by ring
      _ ≤ 2*(4^(oddCount t (shortcut x))*shortcut x) := Nat.mul_le_mul_left 2 h2
      _ = 4^(oddCount t (shortcut x))*(2*shortcut x) := by ring
      _ ≤ 4^(oddCount t (shortcut x))*(4^(x%2)*x) :=
        Nat.mul_le_mul_left _ h1
      _ = _ := by ring

/-- If a rule comparing X and 3^d*X holds identically on a binary cylinder, its
two clocks must agree and the lower input must take d more odd steps. -/
def LiftMatch (d x y : ℕ) : Prop :=
  ∃ t, landing t x=landing t y ∧ oddCount t x=oddCount t y+d

private theorem extend_match {t x y d : ℕ} (meet : landing t x=landing t y)
    (counts : oddCount t x=oddCount t y+d) (a : ℕ) :
    landing (t+a) x=landing (t+a) y ∧ oddCount (t+a) x=oddCount (t+a) y+d := by
  obtain ⟨hx,cx⟩ := add_clock t a x
  obtain ⟨hy,cy⟩ := add_clock t a y
  rw [meet] at hx cx
  exact ⟨hx.trans hy.symm, by omega⟩

theorem match_trans {d f x y z : ℕ} (h1 : LiftMatch d x y) (h2 : LiftMatch f y z) :
    LiftMatch (d+f) x z := by
  obtain ⟨t,ht,hc⟩ := h1
  obtain ⟨s,hs,hd⟩ := h2
  obtain ⟨hxy,cxy⟩ := extend_match ht hc s
  obtain ⟨hyz,cyz⟩ := extend_match hs hd t
  rw [Nat.add_comm s t] at hyz cyz
  exact ⟨t+s,hxy.trans hyz,by omega⟩

/-- An actual arrival at 1 puts an all-clock bound on the initial count difference
that can be absorbed in a comparison with a pure multiple by a power of three. -/
theorem match_cost {d x a : ℕ} (ha : landing a x=1) (h : LiftMatch d x (3^d*x)) :
    4^d * 2^a ≤ 3^d * (4^(oddCount a x)*x) := by
  obtain ⟨t,hm,hc⟩ := h
  let m := t+1
  let S := a+2*m
  have ht : t ≤ S := by dsimp [S,m]; omega
  have hs : t+(S-t)=S := by omega
  obtain ⟨he,ho⟩ := extend_match hm hc (S-t)
  rw [hs] at he ho
  obtain ⟨hx,hp⟩ := add_clock a (2*m) x
  rw [ha,(root_laps m).1] at hx
  rw [ha,(root_laps m).2] at hp
  change landing S x=1 at hx
  change oddCount S x=oddCount a x+m at hp
  have hb := path_growth S (3^d*x)
  rw [←he,hx,Nat.mul_one] at hb
  have hmult := Nat.mul_le_mul_left (4^d) hb
  have left : 2^S=2^a*4^m := by dsimp [S]; rw [pow_add,pow_mul]; rfl
  have right : 4^d*4^(oddCount S (3^d*x)) = 4^(oddCount a x)*4^m := by
    rw [←pow_add,←pow_add]; congr 1; omega
  have scaled : (4^d*2^a)*4^m ≤ (3^d*(4^(oddCount a x)*x))*4^m := calc
    _ = 4^d*2^S := by rw [left]; ring
    _ ≤ _ := hmult
    _ = (4^d*4^(oddCount S (3^d*x)))*(3^d*x) := by ring
    _ = _ := by rw [right]; ring
  exact Nat.le_of_mul_le_mul_right scaled (by positivity)

private theorem bernoulli_three (d : ℕ) : (d+3)*3^d ≤ 3*4^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ 3 d,pow_succ 4 d]
    have h : (d+1+3)*3 ≤ (d+3)*4 := by omega
    nlinarith only [Nat.mul_le_mul_right (3^d) h, ih]

def anchor (r : ℕ) := 21*9^r

private theorem anchor_mul {s r : ℕ} (hs : s≤r) :
    anchor r = 3^(2*(r-s))*anchor s := by
  unfold anchor
  rw [pow_mul]
  change 21*9^r=9^(r-s)*(21*9^s)
  calc
    _ = 21*(9^(r-s)*9^s) := by rw [←pow_add,Nat.sub_add_cancel hs]
    _ = _ := by ring

/-- A finite set of verified terminating bases cannot support an induction on
all exponents whose steps are the parameter-uniform two-anchor mergers above.
There is no upper time limit in LiftMatch. -/
theorem no_finite_affine_induction (B : ℕ) (bases : ∀ s≤B, ∃ a, landing a (anchor s)=1) :
    ¬ (∀ r, B<r → ∃ s<r, LiftMatch (2*(r-s)) (anchor s) (anchor r)) := by
  intro edges
  have chain (r : ℕ) : ∃ s, s≤B ∧ s≤r ∧ LiftMatch (2*(r-s)) (anchor s) (anchor r) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : r≤B
      · exact ⟨r,hr,le_refl _,0,rfl,by simp⟩
      obtain ⟨j,hjr,hedge⟩ := edges r (by omega)
      obtain ⟨s,hs,hsj,hbase⟩ := ih j hjr
      have hc := match_trans hbase hedge
      rw [show 2*(j-s)+2*(r-j)=2*(r-s) by omega] at hc
      exact ⟨s, hs, by omega, hc⟩
  classical
  let A (s : Fin (B+1)) := Classical.choose (bases s.val (by omega))
  let cost (s : Fin (B+1)) := 3*(4^(oddCount (A s) (anchor s.val))*anchor s.val)
  let bound := ∑ s : Fin (B+1), cost s
  let r := B+bound+1
  obtain ⟨s,hs,hsr,hm⟩ := chain r
  let i : Fin (B+1) := ⟨s,by omega⟩
  have hhit : landing (A i) (anchor s)=1 := Classical.choose_spec (bases s hs)
  rw [anchor_mul hsr] at hm
  have hcost := match_cost hhit hm
  let d := 2*(r-s)
  have h1 : 4^d ≤ 3^d*(4^(oddCount (A i) (anchor s))*anchor s) := by
    calc
      4^d = 4^d*1 := (Nat.mul_one _).symm
      _ ≤ 4^d*2^(A i) := Nat.mul_le_mul_left _ (Nat.one_le_two_pow (n:=A i))
      _ ≤ _ := hcost
  have scaled : (d+3)*3^d ≤ cost i*3^d := calc
    _ ≤ 3*4^d := bernoulli_three d
    _ ≤ _ := Nat.mul_le_mul_left 3 h1
    _ = _ := by dsimp only [cost,i]; ring
  have h2 : d+3 ≤ cost i := Nat.le_of_mul_le_mul_right scaled (by positivity)
  have h3 : cost i≤bound := Finset.single_le_sum (fun s _ => Nat.zero_le (cost s)) (Finset.mem_univ i)
  dsimp only [r,d] at h2
  omega

end CollatzStrongInduction
