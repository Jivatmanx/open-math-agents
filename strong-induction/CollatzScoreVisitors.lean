import CollatzNormalizedCatalogue
import CollatzBalancedDeadline

/-! Test a proper tripling at an ordinary state, without any odd-count
alignment. The exact remaining universal claim is termination of this test. -/
namespace CollatzScoreVisitors
open CollatzStrongInduction CollatzLatePowers CollatzTriplingCertificate
open CollatzNormalizedCatalogue CollatzBalancedDeadline CollatzForcedTransfer

set_option autoImplicit false
set_option maxHeartbeats 2000000

def cofactor (a y : ℕ) := (2^a*y-1)/9
def Visit (q y : ℕ) := ∃ a, 1≤a ∧ a≤18 ∧ (2^a*y)%27=10 ∧ 128*cofactor a y<q

/-- The first-hit catalogue needed by the decision exists under the small
tripling prior alone. The target is excluded from the range of indices. -/
theorem family_dates (H : ℕ) (large : 11≤H) (prior : Prior (CollatzPostRise.Q H)) :
    ∃ dates : ℕ → ℕ, ∀ j, 1≤j → j<3^H+1 → FirstHit (X j) (dates j) := by
  classical
  let opportunity (j : ℕ) (h : 1≤j ∧ j<3^H+1) := good_first (catalogue H large prior j h.1 h.2)
  let dates (j : ℕ) := if h : 1≤j ∧ j<3^H+1 then Classical.choose (opportunity j h) else 0
  refine ⟨dates,?_⟩
  intro j pj bj
  have h : 1≤j ∧ j<3^H+1 := ⟨pj,bj⟩
  dsimp only [dates]
  rw [dif_pos h]
  exact Classical.choose_spec (opportunity j h)

private theorem unit_table : ∀ r : Fin 27, r.val%3≠0 →
    ∃ a : Fin 18, (2^(a.val+1)*r.val)%27=10 ∧
      ∀ c : Fin 18, (2^(c.val+1)*r.val)%27=10 → c=a := by decide +kernel

/-- The least positive length of the one-odd, then halving, visitor is
determined uniquely in [1,18] by the observed state modulo 27. -/
theorem unique_clock (y : ℕ) (unit : y%3≠0) :
    ∃ a, 1≤a ∧ a≤18 ∧ (2^a*y)%27=10 ∧
      ∀ c, 1≤c → c≤18 → (2^c*y)%27=10 → c=a := by
  let r : Fin 27 := ⟨y%27,Nat.mod_lt _ (by decide)⟩
  have u : r.val%3≠0 := by dsimp only [r]; omega
  obtain ⟨i,ok,unique⟩ := unit_table r u
  have reduce (a : ℕ) : (2^a*y)%27=(2^a*r.val)%27 := by
    dsimp only [r]; exact (Nat.mul_mod_mod _ _ _).symm
  refine ⟨i.val+1,by omega,by have := i.isLt; omega,(reduce _).trans ok,?_⟩
  intro c pc bc cg
  let j : Fin 18 := ⟨c-1,by omega⟩
  have eq : j.val+1=c := by dsimp only [j]; omega
  have key : (2^(j.val+1)*r.val)%27=10 := by rw [eq,←reduce]; exact cg
  exact eq.symm.trans (congrArg (fun a : Fin 18 => a.val+1) (unique j key))

theorem native_unit (k : ℕ) (pos : 0<k) : X k%3=1 := by
  have div := dvd_trans (by decide : 3∣9) (dvd_pow_self 9 (by omega : k≠0))
  have mod3 := Nat.mod_eq_zero_of_dvd div
  have r := (by decide : 9 ≡ 1 [MOD 8]).pow k
  change 9^k%8=1^k%8 at r
  rw [one_pow] at r
  change 9^k%8=1 at r
  let w := 9^k/8
  have split := Nat.mod_add_div (9^k) 8
  rw [r] at split
  change 1+8*w=9^k at split
  change ((9^k-1)/8)%3=1
  rw [←split] at mod3 ⊢
  have quotient : (1+8*w-1)/8=w := by omega
  rw [quotient]
  omega

theorem unit_path (t x : ℕ) (unit : x%3≠0) : (landing t x)%3≠0 := by
  induction t generalizing x with
  | zero => exact unit
  | succ t ih =>
    apply ih (shortcut x)
    by_cases e : x%2=0
    · have h : 2*shortcut x=x := by rw [shortcut,if_pos e]; omega
      omega
    · have h : 2*shortcut x=3*x+1 := by rw [shortcut,if_neg e]; omega
      omega

theorem visitor (a y : ℕ) (ay : 0<a) (py : 0<y) (rep : (2^a*y)%27=10) :
    cofactor a y%6=1 ∧ 9*cofactor a y+1=2^a*y ∧ landing a (3*cofactor a y)=y := by
  let b := cofactor a y
  have even : (2^a*y)%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have tag : b%6=1 ∧ 9*b+1=2^a*y := by dsimp only [b,cofactor]; omega
  have odd : Odd (3*b) := Nat.odd_iff.mpr (by have := tag.1; omega)
  have prod : 3*(3*b)+1=2^a*y := by omega
  exact ⟨tag.1,tag.2,(cofactor_block odd py ay prod).1⟩

theorem visit_sound (q y : ℕ) (prior : Prior q) (py : 0<y) (seen : Visit q y) :
    ∃ a b, 1≤a ∧ a≤18 ∧ b<q ∧ b%6=1 ∧ Good b ∧ Good (3*b) ∧ landing a (3*b)=y := by
  obtain ⟨a,pa,ba,rep,small⟩ := seen
  obtain ⟨tag,eq,hit⟩ := visitor a y pa py rep
  let b := cofactor a y
  change b%6=1 at tag
  change 128*b<q at small
  have gb := below_least prior (show 0<b by omega) small
  exact ⟨a,b,pa,ba,by omega,tag,gb,prior b (by omega) tag gb,hit⟩

/-- At 1 the visitor is b=7 with a=6. Consequently eventual success of
this explicit cutoff test is equivalent to convergence, including after a
score crossing. No unconditional termination is assumed. -/
theorem visit_iff_good {q x : ℕ} (large : 896<q) (prior : Prior q) (px : 0<x) :
    (∃ t, Visit q (landing t x)) ↔ Good x := by
  constructor
  · rintro ⟨t,seen⟩
    obtain ⟨a,b,_,_,_,_,_,g3,hit⟩ := visit_sound q _ prior (CollatzLateBase.land_pos t px) seen
    exact any_meeting g3 hit.symm
  · intro g
    obtain ⟨t,first⟩ := good_first g
    refine ⟨t,?_⟩
    rw [first.1]
    exact ⟨6,by decide,by decide,by decide,large⟩

end CollatzScoreVisitors
