import CollatzTriplingCertificate
import CollatzForcedTransfer

/-! Uses the least failing tripling cofactor q = 1 mod 6. There is no
assumption about arbitrary smaller inputs of the map x ↦ 9*x+2. -/
namespace CollatzTriplingDescent
open CollatzStrongInduction CollatzLatePowers CollatzForcedTransfer CollatzTriplingCertificate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

private theorem doubles (t n : ℕ) : Good (2^t*n) ↔ Good n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2^(t+1)*n=2*(2^t*n) by rw [pow_succ]; ring]
    exact (even_step _).trans ih

def S (j : ℕ) := 2^(6*j+2)
def Q (j : ℕ) := (S j-1)/3

theorem family (j : ℕ) : 3*Q j+1=S j ∧ Q j%6=1 ∧
    shortcut (Q j)=2^(6*j+1) ∧ Good (Q j) := by
  have div := ((by decide : 2^6 ≡ 1 [MOD 9]).pow j).mul_right 4
  have rep : S j=4*(2^6)^j := by dsimp only [S]; rw [pow_add,pow_mul]; ring
  have mod : S j%9=4 := by
    rw [rep,Nat.mul_comm]; simpa only [Nat.ModEq,one_pow,one_mul] using div
  have half : S j=2*2^(6*j+1) := by dsimp only [S]; rw [show 6*j+2=(6*j+1)+1 by omega,pow_succ]; ring
  have pos : 0<S j := by dsimp only [S]; positivity
  have tag : 3*Q j+1=S j ∧ Q j%6=1 := by dsimp only [Q]; omega
  have st : shortcut (Q j)=2^(6*j+1) := by rw [shortcut,if_neg (by omega),tag.1,half]; omega
  have g : Good (2^(6*j+1)) := by simpa only [Nat.mul_one] using (doubles (6*j+1) 1).mpr good_one
  exact ⟨tag.1,tag.2,st,(shortcut_good _).mpr (st ▸ g)⟩

theorem direct_row (j : ℕ) :
    word (((3*Q j-2)%432)+2)="C" := by
  have reps (i : Fin 432) : (i.val+2)%36=3 → word (i.val+2)="C" := by
    revert i; decide +kernel
  have b := (family j).1
  have mod : S j%36=4 := by
    have x := ((by decide : 2^6 ≡ 1 [MOD 9]).pow j)
    have h : (2^6)^j%9=1 := by simpa [Nat.ModEq] using x
    have e := Nat.mod_add_div ((2^6)^j) 9
    rw [h] at e
    have rep : S j=4*(2^6)^j := by dsimp only [S]; rw [pow_add,pow_mul]; ring
    rw [rep]; omega
  let i : Fin 432 := ⟨(3*Q j-2)%432,by omega⟩
  apply reps i
  dsimp only [i]; omega

private theorem strict_switch (S q v b : ℕ) (prior : Prior q) (Qid : 3*q+1=S) (cls : q%6=1)
    (positive : 0<v) (rep : 8*S=5+3^8*v) (bid : 3*b+1=512*v) (el : b%6=1) : Good (3*q) := by
  have small : 128*v<q := by nlinarith only [Qid,rep,positive]
  have gv := below_least prior positive small
  have earlier : b<q := by nlinarith only [Qid,rep,bid,positive]
  have gb : Good b := by
    have od : b%2=1 := by clear * - el; omega
    apply (odd_step b od).mpr
    rw [bid]; exact (doubles 9 v).mpr gv
  have g3 := prior b earlier el gb
  have form : 3*b=2^9*v-1 := by clear * - bid; omega
  rw [form] at g3
  have endpoint := (odd_run 9 v positive).mp g3
  have oddM : (3*q)%2=1 := by clear * - cls; omega
  have eq : 3^9*v-1=16*shortcut (3*q) := by
    have val : 3^9*v=8*(9*q+1)+1 := by nlinarith only [Qid,rep]
    have last : 2*shortcut (3*q)=9*q+1 := by
      clear * - oddM
      rw [shortcut,if_neg (by omega)]; omega
    rw [val,Nat.add_sub_cancel]
    nlinarith only [last]
  rw [eq] at endpoint
  exact (shortcut_good _).mpr ((doubles 4 _).mp endpoint)

theorem partial_descent (j : ℕ) (res : 8*S j ≡ 5+5*3^8 [MOD 3^10])
    (prior : Prior (Q j)) : Good (3*Q j) := by
  let k := (8*S j)/(3^10)
  have mod : (8*S j)%59049=32810 := res
  have div := Nat.mod_add_div (8*S j) 59049
  rw [mod] at div
  change 32810+59049*k=8*S j at div
  let v := 5+9*k
  let b := 853+1536*k
  apply strict_switch (S j) (Q j) v b prior (family j).1 (family j).2.1
  · dsimp only [v]; positivity
  · calc
      8*S j=32810+59049*k := div.symm
      _=5+3^8*v := by dsimp only [v]; ring
  · dsimp only [b,v]; ring
  · dsimp only [b]; simp [Nat.add_mod,Nat.mul_mod]

/-- An infinite subprogression using one strictly smaller legal C move. -/
theorem progression (i : ℕ) (prior : Prior (Q (3324+6561*i))) :
    Good (3*Q (3324+6561*i)) := by
  apply partial_descent _ _ prior
  have per := ((by decide +kernel : 2^39366 ≡ 1 [MOD 3^10]).pow i)
  have mix := per.mul_left (2^19949)
  rw [←pow_mul,←pow_add,one_pow,Nat.mul_one] at mix
  have base : 2^19949 ≡ 5+5*3^8 [MOD 3^10] := by decide +kernel
  have rep : 8*S (3324+6561*i)=2^(19949+39366*i) := by
    change 2^3*2^(6*(3324+6561*i)+2)=_
    rw [←pow_add,show 3+(6*(3324+6561*i)+2)=19949+39366*i by omega]
  rw [rep]
  exact mix.trans base

/-- A legal replacement for one mixed class of the former valuation-one
switch. The only hypothesis used is at the odd cofactor b itself. -/
theorem mixed_replacement (s : ℕ) (dy : 16∣s+2) (ternary : s%27=24)
    (known : Good (2*s+1)) (prior : Prior (2*s+1)) : Good (3*(2*s+1)) := by
  obtain ⟨t,dt⟩ := dy
  let b := (16*s+3)/9
  have eq : 9*b=16*s+3 := by dsimp [b]; omega
  have el : b%6=1 := by dsimp only [b]; omega
  have lt : b<2*s+1 := by omega
  have little : landing 2 b=4*s+2 := by
    have bb : b%4=3 := by omega
    rw [landing,shortcut,if_neg (by omega),landing,shortcut,if_neg (by omega)]
    change (3*((3*b+1)/2)+1)/2=4*s+2; omega
  have gz : Good (4*s+2) := by
    rw [show 4*s+2=2*(2*s+1) by ring]; exact (even_step _).mpr known
  have gb := (landing_good 2 b).mpr (Eq.mpr (congrArg Good little) gz)
  have licensed := prior b lt el gb
  have high := (complementary 4 (9*s+5) 13 (9*t) (by omega)).1
  change landing 4 (9*s+5)+7=9*(9*t) at high
  have low := (complementary 7 (8*s+2) 14 t (by omega)).1
  change landing 7 (8*s+2)+7=81*t at low
  have st : shortcut (3*b)=8*s+2 := by rw [shortcut,if_neg (by omega)]; omega
  have stq : shortcut (3*(2*s+1))=9*s+5 := by rw [shortcut,if_neg (by omega)]; omega
  apply (shortcut_good _).mpr
  rw [stq]
  have lowG := (shortcut_good _).mp licensed
  rw [st] at lowG
  exact any_meeting (a:=4) (b:=7) lowG (by omega)

end CollatzTriplingDescent
