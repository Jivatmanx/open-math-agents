import CollatzZeroBase

namespace CollatzZeroFinite
open CollatzStrongInduction CollatzZero CollatzNormalizedCatalogue CollatzOneOddIndex
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def modNine : ℕ → ℕ → ℕ → ℕ
  | 0,_,b => 1%b
  | f+1,n,b => ((modNine f (n/2) b)^2*9^(n%2))%b

private theorem correct (f n b : ℕ) (size : n<2^f) : 9^n ≡ modNine f n b [MOD b] := by
  induction f generalizing n with
  | zero =>
    have z : n=0 := by simpa using size
    simp [z,modNine,Nat.ModEq]
  | succ f ih =>
    have sm : n/2<2^f := by rw [pow_succ] at size; omega
    have eq : 9^n=(9^(n/2))^2*9^(n%2) := by rw [←pow_mul,←pow_add]; congr 1; omega
    change 9^n%b=(((modNine f (n/2) b)^2*9^(n%2))%b)%b
    rw [Nat.mod_mod,eq]
    exact ((ih (n/2) sm).pow 2).mul_right _

def stats : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,x,p => (x,p)
  | t+1,x,p => stats t (shortcut x) (p+x%2)

private theorem stats_eq (t x p : ℕ) : stats t x p=(landing t x,p+oddCount t x) := by
  induction t generalizing x p with
  | zero => simp [stats,landing,oddCount]
  | succ t ih => simp [stats,landing,oddCount,ih,Nat.add_assoc]

def Check (H l u t : ℕ) :=
  let j := m H-l
  let b := 8*2^t
  let r := modNine 145 j b
  let x := (9^l*r-17)/8
  let y := (9^u*r-1)/8
  let z := stats t x 0
  let v := stats t y 0
  decide (j+l=m H ∧ 0<j+u ∧ 2*(j+u)+9≤h H ∧ t≤2*h H ∧ j<2^145 ∧ r<b ∧
    17≤9^l*r ∧ 1≤9^u*r ∧ z.1=v.1 ∧ z.2+2*l=v.2+2*u)

theorem sound (H l u t : ℕ) (ok : Check H l u t=true) :
    Stopped (h H) (CollatzPostRise.Q H) (m H) := by
  let j := m H-l
  let b := 8*2^t
  let r := modNine 145 j b
  let x := (9^l*r-17)/8
  let y := (9^u*r-1)/8
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (stats t x 0).1=(stats t y 0).1 ∧ _) = true at ok
  simp only [decide_eq_true_eq,stats_eq,zero_add] at ok
  obtain ⟨jm,jp,early,cap,len,rb,xp,yp,eq,grade⟩ := ok
  change j+l=m H at jm
  change j<2^145 at len
  change r<b at rb
  change 17≤9^l*r at xp
  change 1≤9^u*r at yp
  change oddCount t x+2*l=oddCount t y+2*u at grade
  have md := correct 145 j b len
  change 9^j%b=r%b at md
  rw [Nat.mod_eq_of_lt rb] at md
  let w := 9^j/b
  have rep : 9^j=r+b*w := by dsimp [w]; rw [←md,Nat.mod_add_div]
  have px (i : ℕ) : 9^(j+i)=9^i*r+8*(2^t*(9^i*w)) := by rw [pow_add,rep]; dsimp [b]; ring
  have zx : X (m H)-2=x+2^t*(9^l*w) := by
    change Z (m H)=_
    rw [←jm,ordinaryZ,px]
    dsimp only [x]; omega
  have zy : X (j+u)=y+2^t*(9^u*w) := by
    change (9^(j+u)-1)/8=_
    rw [px]; dsimp only [y]; omega
  refine Or.inr ⟨j+u,t,t,jp,early,cap,cap,?_⟩
  rw [zx,zy,landing_cylinder,landing_cylinder,eq]
  congr 1
  rw [←Nat.mul_assoc,←Nat.mul_assoc,show (9:ℕ)^l=3^(2*l) by rw [pow_mul]; rfl,
      show (9:ℕ)^u=3^(2*u) by rw [pow_mul]; rfl,←pow_add,←pow_add,grade]

end CollatzZeroFinite
