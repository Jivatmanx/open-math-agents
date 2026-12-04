import CollatzStrongInduction
import Mathlib.Tactic.IntervalCases

/-! Fixed positive inputs, uniform dyadic tests and alternative lower witnesses.
The external finite-horizon coalescence estimate used in the accompanying
note is not an axiom of this file. The results here are deterministic. -/
namespace CollatzTerminalMergers
open CollatzStrongInduction

private theorem compose (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut x)

private theorem halves (t x : ℕ) : landing t (2^t*x)=x := by
  induction t generalizing x with
  | zero => simp [landing]
  | succ t ih =>
    rw [pow_succ,show 2^t*2*x=2*(2^t*x) by ring,landing]
    simpa [shortcut] using ih x

theorem adjacent_lift (z : ℕ) :
    landing 3 (8*z)=z ∧ landing 3 (8*z+1)=9*z+2 := by
  constructor
  · exact halves 3 z
  · rw [show 8*z+1=1+2^3*z by ring,landing_cylinder]
    rw [show landing 3 1=2 by decide,show oddCount 3 1=2 by decide]; ring

theorem all_iff_adjacent : (∀ n, 0<n → Good n) ↔
    ∀ z, z%3=2 → Good (8*z) → Good (8*z+1) := by
  rw [all_iff_directed]
  have eq (z : ℕ) : (Good (8*z) ↔ Good z) ∧ (Good (8*z+1) ↔ Good (9*z+2)) := by
    obtain ⟨a,b⟩ := adjacent_lift z
    exact ⟨by simpa only [a] using landing_good 3 (8*z),
      by simpa only [b] using landing_good 3 (8*z+1)⟩
  constructor
  · intro h z hz g; exact (eq z).2.mpr (h z hz ((eq z).1.mp g))
  · intro h z hz g; exact (eq z).2.mp (h z hz ((eq z).1.mpr g))

theorem terminal_lift (x : ℕ) :
    landing 3 (8*x)=x ∧ landing 3 (8*x+7)=27*x+26 := by
  refine ⟨halves 3 x,?_⟩
  rw [show 8*x+7=7+2^3*x by ring,landing_cylinder]
  rw [show landing 3 7=26 by decide,show oddCount 3 7=3 by decide]; ring

theorem padding_start (j w : ℕ) : landing (2*j) (9*(4^j*w)+2)=9*3^j*w+2 := by
  have pad (t a : ℕ) : landing (2*t) (4^t*a+2)=3^t*a+2 := by
    induction t generalizing a with
    | zero => simp [landing]
    | succ t ih =>
      have pair (v : ℕ) : landing 2 (4*v+2)=3*v+2 := by
        simp only [landing,shortcut]; split_ifs <;> omega
      rw [show 2*(t+1)=2+2*t by omega,compose,pow_succ,
        show 4^t*4*a+2=4*(4^t*a)+2 by ring,pair,
        show 3*(4^t*a)+2=4^t*(3*a)+2 by ring,ih,pow_succ]; ring
  rw [show 9*(4^j*w)+2=4^j*(9*w)+2 by ring,pad]; ring

theorem padding_pair (v : ℕ) :
    shortcut (18*v+1)=27*v+2 ∧ shortcut (18*v+4)=9*v+2 := by
  unfold shortcut; split_ifs <;> omega

/-- The alternative input is larger in value and has a shorter lower witness. -/
theorem small_detour (j : ℕ) :
    landing 5 (96*j+23)=81*j+20 ∧ landing 2 (108*j+26)=81*j+20 ∧
    landing 3 (9*(96*j+23)+2)=9*(108*j+26)+2 := by
  have a := landing_cylinder 5 23 (3*j)
  have b := landing_cylinder 2 26 (27*j)
  have c := landing_cylinder 3 209 (108*j)
  rw [show landing 5 23=20 by decide,show oddCount 5 23=3 by decide] at a
  rw [show landing 2 26=20 by decide,show oddCount 2 26=1 by decide] at b
  rw [show landing 3 209=236 by decide,show oddCount 3 209=2 by decide] at c
  convert And.intro a (And.intro b c) using 2 <;> ring_nf

theorem shorter_witness (j t : ℕ) (hit : landing (5+t) (96*j+23)=1) :
    (108*j+26)%3=2 ∧ landing (2+t) (108*j+26)=1 ∧
      (Good (9*(96*j+23)+2) ↔ Good (9*(108*j+26)+2)) := by
  obtain ⟨a,b,c⟩ := small_detour j
  rw [compose,a] at hit
  refine ⟨by omega,by rwa [compose,b],?_⟩
  simpa only [c] using landing_good 3 (9*(96*j+23)+2)

private theorem different_phase (t : ℕ) : landing t 1≠landing t 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    change landing t (shortcut 1)≠landing t (shortcut 2)
    rw [show shortcut 1=2 by decide,show shortcut 2=1 by decide]
    exact Ne.symm ih

theorem fixed_exception (t : ℕ) : landing t 119≠landing t 1073 := by
  have low : landing 23 119=1 := by decide
  have high : landing 23 1073=2 := by decide
  rcases le_total t 23 with h|h
  · intro e
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,compose] at low high
    rw [e,high] at low; omega
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,compose,compose,low,high]; exact different_phase k

/-- The two finite paths used to replace a power-of-two witness by a shorter
eligible input. -/
def anchor := 971065213403703950
def core := 758516577961482728
def alternative (v : ℕ) := anchor+2^59*(3*v)

set_option maxRecDepth 8192 in
private theorem seeds :
    landing 59 anchor=core ∧ oddCount 59 anchor=37 ∧
    landing 43 (9*anchor+2)=820023+2^16*core ∧ oddCount 43 (9*anchor+2)=35 ∧
    landing 283 820023=1 ∧ oddCount 283 820023=166 ∧
    landing 329 2=1 ∧ oddCount 329 2=164 := by decide

theorem ternary_lifts (v : ℕ) :
    landing 59 (alternative v)=core+3^38*v ∧
    landing 43 (9*alternative v+2)=820023+2^16*(core+3^38*v) := by
  obtain ⟨a,b,c,d,_⟩ := seeds
  unfold alternative
  constructor
  · rw [landing_cylinder,a,b]; ring
  · rw [show 9*(anchor+2^59*(3*v))+2=(9*anchor+2)+2^43*(2^16*(27*v)) by ring,
      landing_cylinder,c,d]; ring

set_option exponentiation.threshold 1024 in
theorem ternary_rank_drop (s v : ℕ) (shape : core+3^38*v=2^(267+s)) :
    (alternative v)%3=2 ∧ landing (326+s) (alternative v)=1 ∧
    landing 326 (9*alternative v+2)=landing 329 (9*2^(329+s)+2) := by
  obtain ⟨a,b⟩ := ternary_lifts v
  obtain ⟨_,_,_,_,l,q,y,p⟩ := seeds
  rw [shape] at a b
  have m : (alternative v)%3=2 := by
    unfold alternative anchor
    omega
  refine ⟨m,?_,?_⟩
  · rw [show 326+s=59+(267+s) by omega,compose,a]
    simpa using halves (267+s) 1
  · rw [show 326=43+283 by decide,compose,b,
      show 820023+2^16*2^(267+s)=820023+2^283*2^s by rw [pow_add]; ring,
      landing_cylinder,l,q,show 9*2^(329+s)+2=2+2^329*(9*2^s) by rw [pow_add]; ring,
      landing_cylinder,y,p]; ring

/- Binary modular powering verifies the large exponent without materializing
the power of two. -/
private def powResidue (M : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%M
  | f+1,n =>
    let p := powResidue M f (n/2)
    (p*p*2^(n%2))%M

private theorem powResidue_spec (M f n : ℕ) (hn : n<2^f) :
    powResidue M f n=(2^n)%M := by
  induction f generalizing n with
  | zero =>
    have z : n=0 := by simpa using hn
    simp [z,powResidue]
  | succ f ih =>
    rw [pow_succ] at hn
    rw [powResidue,ih _ (by omega)]
    have e : 2^n=2^(n/2)*2^(n/2)*2^(n%2) := by
      calc
        2^n=2^((n/2+n/2)+n%2) := by congr 1; omega
        _ = _ := by rw [pow_add,pow_add]
    have hmod : 2^(n/2)%M ≡ 2^(n/2) [MOD M] := by simp [Nat.ModEq]
    exact ((hmod.mul hmod).mul_right _).trans (by rw [e])

def exponentBase := 319575546264677795
def exponentPeriod := 900567811781994726

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem residues : 2^(exponentBase-62) ≡ core [MOD 3^38] ∧
    2^exponentPeriod ≡ 1 [MOD 3^38] := by
  constructor
  · unfold Nat.ModEq
    rw [←powResidue_spec (3^38) 60 (exponentBase-62) (by decide)]; decide
  · unfold Nat.ModEq
    rw [←powResidue_spec (3^38) 60 exponentPeriod (by decide)]; decide

theorem ternary_class (i : ℕ) :
    let m := exponentBase+exponentPeriod*i
    ∃ u t, u%3=2 ∧ t<m ∧ landing t u=1 ∧
      landing 326 (9*u+2)=landing 329 (9*2^m+2) := by
  dsimp only
  let s := exponentBase-329+exponentPeriod*i
  have e : exponentBase+exponentPeriod*i=329+s := by dsimp [s,exponentBase]; omega
  have splitPow : 267+s=(exponentBase-62)+exponentPeriod*i := by dsimp [s,exponentBase]; omega
  have modeq : 2^(267+s) ≡ core [MOD 3^38] := by
    rw [splitPow,pow_add,pow_mul]
    simpa using residues.1.mul (residues.2.pow i)
  have cb : core<3^38 := by decide
  change 2^(267+s)%3^38=core%3^38 at modeq
  have rem : 2^(267+s)%3^38=core := by rwa [Nat.mod_eq_of_lt cb] at modeq
  let v := 2^(267+s)/3^38
  have shape : core+3^38*v=2^(267+s) := by
    dsimp [v]; rw [←rem]; exact Nat.mod_add_div _ _
  obtain ⟨hu,hit,meet⟩ := ternary_rank_drop s v shape
  refine ⟨alternative v,326+s,hu,by omega,hit,?_⟩
  rw [e]; exact meet

end CollatzTerminalMergers
