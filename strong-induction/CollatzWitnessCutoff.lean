import CollatzNumericalDescent

/-! A linear ordinary convergence cutoff under the numerical directed prior.
The two signed lifts are used in the ordinary strong induction only for
long initial odd runs. -/
namespace CollatzWitnessCutoff
open CollatzStrongInduction CollatzLatePowers CollatzNumericalDescent

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem pair (i j V X Y A B x y : ℕ)
    (left : x=X+2^i*(A*V)) (right : y=Y+2^j*(B*V))
    (hit : landing i X=landing j Y)
    (slope : 3^(oddCount i X)*A=3^(oddCount j Y)*B) : landing i x=landing j y := by
  have e1 := landing_cylinder i X (A*V)
  have e2 := landing_cylinder j Y (B*V)
  calc
    landing i x = landing i (X+2^i*(A*V)) := congrArg (landing i) left
    _ = landing j Y+(3^(oddCount j Y)*B)*V := by rw [e1,hit,←Nat.mul_assoc,slope]
    _ = landing j y := by rw [right,e2,Nat.mul_assoc]

def S (t : ℕ) := 2^23*(t+1)

theorem long_words (t : ℕ) :
    let x := S t
    (landing 35 (4096*x-818)=landing 16 (2^16*(t+1)-1) ∧
      landing 16 (9*(4096*x-818)+2)=landing 4 (x-1)) ∧
    (landing 21 (256*x-114)=landing 9 (2^19*(t+1)-1) ∧
      landing 10 (9*(256*x-114)+2)=landing 2 (x-1)) := by
  dsimp only
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply pair 35 16 t (2^35-818) (2^16-1) 1 1 <;> first | decide +kernel | (unfold S; omega) | omega
  · apply pair 16 4 t (9*(2^35-818)+2) (2^23-1) (9*2^19) (2^19) <;>
      first | decide +kernel | (unfold S; omega)
  · apply pair 21 9 t (2^31-114) (2^19-1) (2^10) (2^10) <;>
      first | decide +kernel | (unfold S; omega) | omega
  · apply pair 10 2 t (9*(2^31-114)+2) (2^23-1) (9*2^21) (2^21) <;>
      first | decide +kernel | (unfold S; omega)

private theorem from_smaller (z x y n a b c d : ℕ) (prior : Prior z)
    (source : x<z) (res : x%3=2) (lo : landing a x=landing b y)
    (hi : landing c (9*x+2)=landing d n) (gy : Good y) : Good n := by
  have gx : Good x := any_meeting gy lo
  exact any_meeting (prior _ source res gx) hi.symm

private theorem units {x : ℕ} (h : x%3≠0) : x%3=1 ∨ x%3=2 := by omega

private theorem first_res (x : ℕ) (pos : 0<x) (r : x%3=1) : (4096*x-818)%3=2 := by
  obtain ⟨d,id⟩ : ∃ d, x=3*d+1 := ⟨x/3,by omega⟩
  rw [id,show 4096*(3*d+1)-818=3*(4096*d+1092)+2 by omega]
  omega

private theorem second_res (x : ℕ) (pos : 0<x) (r : x%3=2) : (256*x-114)%3=2 := by
  obtain ⟨d,id⟩ : ∃ d, x=3*d+2 := ⟨x/3,by omega⟩
  rw [id,show 256*(3*d+2)-114=3*(256*d+132)+2 by omega]
  omega

private theorem long_closed (t z : ℕ) (prior : Prior z) (sz : 4096*S t≤z) (unit : S t%3≠0)
    (first : Good (2^16*(t+1)-1)) (second : Good (2^19*(t+1)-1)) : Good (S t-1) := by
  have pos : 0<S t := by dsimp [S]; positivity
  rcases units unit with r|r
  · have small : 4096*S t-818<z := by omega
    exact from_smaller z _ _ _ 35 16 16 4 prior small (first_res _ pos r)
      (long_words t).1.1 (long_words t).1.2 first
  · have small : 256*S t-114<z := by omega
    exact from_smaller z _ _ _ 21 9 10 2 prior small (second_res _ pos r)
      (long_words t).2.1 (long_words t).2.2 second

private theorem earlier (t n : ℕ) (top : S t-1≤n) :
    (0<2^16*(t+1)-1 ∧ 2^16*(t+1)-1<n) ∧ (0<2^19*(t+1)-1 ∧ 2^19*(t+1)-1<n) := by
  dsimp [S] at top; omega

/-- Certified convergence for every positive input through N. -/
theorem linear_cutoff (z N : ℕ) (prior : Prior z) (budget : 4096*(N+1)≤z) : Through N := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos hn
    apply (through_iff n).mpr _ n pos (le_refl _)
    intro k u w hk uodd uunit eq _ startLe goodw
    let x := 2^(k+1)*u
    have up : 0<u := by omega
    have xp : 0<x := by dsimp only [x]; positivity
    change x-1≤n at startLe
    have xmax : x≤N+1 := by omega
    by_cases short : k<22
    · have rate : 3^k≤16384*2^(k+1) := by interval_cases k <;> decide
      have lower := Nat.mul_le_mul_right u rate
      have ub := Nat.mul_le_mul_left 16384 xmax
      dsimp only [x] at ub
      have wb : w<z := by nlinarith only [eq,lower,ub,budget]
      exact prior _ wb (transfer_residue hk eq) goodw
    · have dv : 2^23∣x := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 23≤k+1 by omega)) _
      obtain ⟨f,xf⟩ := dv
      have fp : 0<f := by omega
      let t := f-1
      have tf : t+1=f := by dsimp only [t]; omega
      have rep : x=S t := by dsimp only [S]; rw [tf,xf]
      have unit : x%3≠0 := by
        intro bad
        have d : 3∣2^(k+1)*u := Nat.dvd_of_mod_eq_zero bad
        have co : Nat.Coprime 3 (2^(k+1)) := (by decide : Nat.Coprime 3 2).pow_right _
        exact uunit (Nat.mod_eq_zero_of_dvd (co.dvd_of_dvd_mul_left d))
      have bounds := earlier t n (Eq.mp (congrArg (fun b => b-1≤n) rep) startLe)
      have g1 := ih _ bounds.1.2 bounds.1.1 (bounds.1.2.le.trans hn)
      have g2 := ih _ bounds.2.2 bounds.2.1 (bounds.2.2.le.trans hn)
      have price := (Nat.mul_le_mul_left 4096 xmax).trans budget
      have g := long_closed t z prior (Eq.mp (congrArg (fun b => 4096*b≤z) rep) price)
        (Eq.mp (congrArg (fun b => b%3≠0) rep) unit) g1 g2
      have outcome := Eq.mpr (congrArg (fun v => Good (v-1)) rep) g
      exact (remaining_run (k:=k) up eq).1.mp outcome

end CollatzWitnessCutoff
