import CollatzMersenneDecision
import CollatzExactDepth

/-! Certified post-rise connections for e=2+2*3^H. The only transfer
hypothesis is strictly smaller tripling at inputs congruent to 1 modulo 6. -/
namespace CollatzPostRise
open CollatzStrongInduction CollatzForcedTransfer CollatzTriplingCertificate
open CollatzLatePowers CollatzExactDepth

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def E (H : ℕ) := 2+2*3^H
def mers (e : ℕ) := 2^e-1
def Q (H : ℕ) := mers (E H)/3
def U (H : ℕ) := (2^(E H-2)-1)/3^(H+1)

private theorem fate (e : ℕ) : Good (mers e) ↔ Good (3^e-1) := by
  simpa only [mers,Nat.mul_one] using odd_run e 1 (by decide)

private theorem meet_good (x y t s : ℕ) (eq : landing t x=landing s y) (g : Good y) :
    Good x := (landing_good t x).mpr (Eq.mpr (congrArg Good eq) ((landing_good s y).mp g))

private theorem before (e : ℕ) : landing e (mers e)=3^e-1 := by
  simpa only [mers,Nat.mul_one] using (CollatzMersenneShadow.climb e 1 (by decide)).1

theorem adjacent_even (e : ℕ) (large : 2≤e) (even : e%2=0) :
    landing (e+1) (mers (e-1))=(3^e-1)/4 ∧
    landing (e+2) (mers e)=(3^e-1)/4 := by
  let t := e/2-1
  have index : e-1=2*t+1 := by dsimp only [t]; omega
  have md := (((by decide : 3^2 ≡ 1 [MOD 4]).pow t).mul_right 3)
  have res : 3^(e-1)%4=3 := by
    rw [index,pow_succ,pow_mul]
    simpa only [Nat.ModEq,one_pow,one_mul] using md
  let k := 3^(e-1)/4
  have base : 3^(e-1)=4*k+3 := by dsimp only [k]; omega
  have mul : 3^e=3*(4*k+3) := by
    conv_lhs => rw [show e=(e-1)+1 by omega,pow_succ,base]
    ring
  have ends : landing 2 (3*(4*k+3)-1)=3*k+2 ∧ landing 2 ((4*k+3)-1)=3*k+2 := by
    simp only [landing,shortcut]; split_ifs <;> omega
  have lo : landing (e+1) (mers (e-1))=3*k+2 := calc
    _ = landing 2 (landing (e-1) (mers (e-1))) := by
      rw [show e+1=(e-1)+2 by omega]; exact (clocks _ _ _).1
    _ = _ := by rw [before,base]; exact ends.2
  have hi : landing (e+2) (mers e)=3*k+2 := calc
    _ = landing 2 (landing e (mers e)) := (clocks _ _ _).1
    _ = _ := by rw [before,mul]; exact ends.1
  rw [lo,hi,mul]; omega

private theorem bit_period (s : ℕ) : ∃ w : ℕ, 3^(2^(s+1))=1+2^(s+3)*w := by
  induction s with
  | zero => exact ⟨1,by decide⟩
  | succ s ih =>
    obtain ⟨w,eq⟩ := ih
    refine ⟨w+2^(s+2)*w^2,?_⟩
    rw [pow_succ 2 (s+1),pow_mul 3 (2^(s+1)) 2,eq,
      show s+1+3=(s+3)+1 by omega,pow_succ 2 (s+3),pow_succ 2 (s+2)]
    ring

private theorem bit_periods (s n : ℕ) : ∃ w : ℕ, 3^(2^(s+1)*n)=1+2^(s+3)*w := by
  obtain ⟨b,id⟩ := bit_period s
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,eq⟩ := ih
    refine ⟨w+b+2^(s+3)*w*b,?_⟩
    rw [Nat.mul_succ,pow_add,eq,id]; ring

private theorem lift_H (h s n d R : ℕ) (large : d≤E h)
    (known : 3^(E h-d) ≡ R [MOD 2^(s+6)]) :
    3^(E (h+2^(s+1)*n)-d) ≡ R [MOD 2^(s+6)] := by
  obtain ⟨z,eq⟩ := bit_periods s n
  have ix : E (h+2^(s+1)*n)=E h+2^(s+4)*(3^h*z) := by
    dsimp only [E]; rw [pow_add,eq,show s+4=(s+3)+1 by omega,pow_succ 2 (s+3)]; ring
  obtain ⟨v,per⟩ := bit_periods (s+3) (3^h*z)
  have exp : E (h+2^(s+1)*n)-d=(E h-d)+2^(s+4)*(3^h*z) := by rw [ix]; omega
  change 3^(2^(s+4)*(3^h*z))=1+2^(s+6)*v at per
  apply Nat.ModEq.trans _ known
  rw [exp,pow_add 3 (E h-d),per,show 3^(E h-d)*(1+2^(s+6)*v)=3^(E h-d)+2^(s+6)*(3^(E h-d)*v) by ring]
  simp [Nat.ModEq]

private theorem lifted_pair (e d t R : ℕ) (fit : d≤e) (pos : 0<R) (small : R<2^t)
    (res : 3^(e-d) ≡ R [MOD 2^t])
    (same : landing t (3^d*R-1)=landing t (R-1))
    (grade : 3^(oddCount t (R-1))=3^d*3^(oddCount t (3^d*R-1))) :
    landing t (3^e-1)=landing t (3^(e-d)-1) := by
  let v := 3^(e-d)/2^t
  have rep : 3^(e-d)=R+2^t*v := by
    change 3^(e-d)%2^t=R%2^t at res
    rw [Nat.mod_eq_of_lt small] at res
    have eq := Nat.mod_add_div (3^(e-d)) (2^t); rw [res] at eq; exact eq.symm
  have xp : 3^e=3^d*(R+2^t*v) := by rw [←rep,←pow_add,show d+(e-d)=e by omega]
  have rp : 0<3^d*R := by positivity
  have x1 : 3^e-1=(3^d*R-1)+2^t*(3^d*v) := by
    rw [xp,show 3^d*(R+2^t*v)=3^d*R+2^t*(3^d*v) by ring]; omega
  have x2 : 3^(e-d)-1=(R-1)+2^t*v := by omega
  calc
    _ = landing t ((3^d*R-1)+2^t*(3^d*v)) := congrArg (landing t) x1
    _ = landing t (3^d*R-1)+3^(oddCount t (3^d*R-1))*(3^d*v) := landing_cylinder _ _ _
    _ = landing t (R-1)+3^(oddCount t (R-1))*v := by rw [same,grade]; ring
    _ = landing t ((R-1)+2^t*v) := (landing_cylinder _ _ _).symm
    _ = _ := congrArg (landing t) x2.symm

theorem benchmark_check : landing 32 (3^56-1)=799466813982583695245 ∧
    landing 32 (3^50-1)=799466813982583695245 ∧
    oddCount 32 (3^56-1)=8 ∧ oddCount 32 (3^50-1)=14 := by decide +kernel

theorem benchmark_lift (n : ℕ) :
    let e := E (3+2^27*n)
    landing 32 (3^e-1)=landing 32 (3^(e-6)-1) := by
  dsimp only
  have r := lift_H 3 26 n 6 3500008393 (by decide) (by decide +kernel)
  have fit : 6≤E (3+2^27*n) := by
    dsimp only [E]
    have le := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3≤3+2^27*n by omega)
    omega
  exact lifted_pair _ 6 32 3500008393 fit (by decide) (by decide) r
    (by decide +kernel) (by decide +kernel)

theorem benchmark_good (n : ℕ) (prior : Prior (Q (3+2^27*n))) : Good (mers (E (3+2^27*n))) := by
  let H := 3+2^27*n
  let t := 3^(H-1)-1
  have hp : 3≤H := by dsimp only [H]; omega
  have pos : 0<3^(H-1) := by positivity
  have eId : E H=6*t+8 := by
    have power : 3^H=3^(H-1)*3 := by nth_rw 1 [show H=(H-1)+1 by omega]; rw [pow_succ]
    dsimp only [E,t]; rw [power]; omega
  have smaller := CollatzTriplingDescent.family t
  let b := CollatzTriplingDescent.Q t
  have old : 3*b=mers (E H-6) := by
    rw [eId,show 6*t+8-6=6*t+2 by omega]
    have eq := smaller.1
    change 3*b+1=2^(6*t+2) at eq; dsimp only [mers]; omega
  have bound : b<Q H := by
    have split : 2^(6*t+8)=2^(6*t+2)*64 := by rw [show 6*t+8=(6*t+2)+6 by omega,pow_add]; rfl
    have first := smaller.1
    change 3*b+1=2^(6*t+2) at first
    change b<(2^(E H)-1)/3
    rw [eId,split]
    omega
  have gb := prior b bound smaller.2.1 smaller.2.2.2
  have gm := Eq.mp (congrArg Good old) gb
  have goodSmall := (fate (E H-6)).mp gm
  exact (fate _).mpr (meet_good _ _ 32 32 (benchmark_lift n) goodSmall)

private theorem unit_succ (k : ℕ) :
    ∃ v : ℕ, 4^(3^(k+1))=1+3^(k+2)*(7+9*v) := by
  induction k with
  | zero => exact ⟨0,by decide⟩
  | succ k ih =>
    obtain ⟨v,eq⟩ := ih
    let x := 7+9*v
    change 4^(3^(k+1))=1+3^(k+2)*x at eq
    refine ⟨v+3^k*x^2+3^(2*k+1)*x^3,?_⟩
    rw [pow_succ 3 (k+1),pow_mul 4 (3^(k+1)) 3,eq,
      show k+1+2=k+3 by omega,show k+3=k+2+1 by omega,pow_succ 3 (k+2),
      show k+2=k+1+1 by omega,pow_succ 3 (k+1),show 2*k+1=k+k+1 by omega,
      pow_succ 3 (k+k),pow_add 3 k k,pow_succ 3 k]
    dsimp only [x]; ring

theorem unit_spec (H : ℕ) (pos : 0<H) :
    2^(E H-2)=1+3^(H+1)*U H ∧ U H%9=7 ∧ U H%2=1 ∧ Q H=4*3^H*U H+1 := by
  obtain ⟨k,hk⟩ : ∃ k, H=k+1 := ⟨H-1,by omega⟩
  obtain ⟨v,seed⟩ := unit_succ k
  have exponent : E H-2=2*3^H := by dsimp only [E]; omega
  have form : 2^(E H-2)=1+3^(H+1)*(7+9*v) := by rw [exponent,pow_mul,hk]; exact seed
  have p3 : 0<3^(H+1) := by positivity
  have uq : U H=7+9*v := by dsimp only [U]; rw [form,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ p3]
  have h : 2^(E H-2)=1+3^(H+1)*U H := by rwa [uq]
  have epos : 2≤E H := by dsimp only [E]; omega
  have four : 2^(E H)=4*2^(E H-2) := by
    conv_lhs => rw [show E H=2+(E H-2) by omega,pow_add]
    rfl
  have powEven : 2∣2^(E H-2) := dvd_pow_self 2 (by
    have c : 0<3^H := by positivity
    omega)
  have odd3 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=H+1))
  have even := Nat.mod_eq_zero_of_dvd powEven
  rw [h,Nat.add_mod,Nat.mul_mod,odd3,Nat.one_mul] at even
  have qEq : Q H=4*3^H*U H+1 := by
    have norm : 2^(E H)=3*(4*3^H*U H+1)+1 := by rw [four,h,pow_succ 3 H]; ring
    dsimp only [Q,mers]; rw [norm]; omega
  exact ⟨h,by rw [uq]; omega,by omega,qEq⟩

theorem offered (H l : ℕ) (big : 4≤H) (cl : l%6=4) (lim : 2^l≤12*3^H)
    (prior : Prior (Q H)) :
    let u := U H
    let b := (2^l*u-1)/3
    0<u ∧ 128*u<Q H ∧ b%6=1 ∧ b<Q H ∧ landing l b=u ∧
      landing l (3*b)=3^l*u-1 ∧ Good (3^l*u-1) := by
  dsimp only
  obtain ⟨_,ur,_,qeq⟩ := unit_spec H (by omega)
  let u := U H
  let b := (2^l*u-1)/3
  change U H%9=7 at ur
  have up : 0<u := by change u%9=7 at ur; omega
  have large := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) big
  have low : 128*u<Q H := by
    change Q H=4*3^H*u+1 at qeq
    nlinarith only [qeq,Nat.mul_le_mul_right u large,up]
  have pr := (((by decide : 2^6 ≡ 1 [MOD 9]).pow (l/6)).mul_right 16)
  have md : 2^l%9=7 := by
    have eq : l=6*(l/6)+4 := by omega
    nth_rw 1 [eq]; rw [pow_add,pow_mul]
    change (2^6)^(l/6)*16%9=16%9
    simpa only [Nat.ModEq,one_pow,one_mul] using pr
  have r : (2^l*u)%9=4 := by rw [Nat.mul_mod,md]; change _*(U H%9)%9=_; rw [ur]
  have ev : (2^l*u)%2=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have value : 0<2^l*u := by positivity
  have tag : 3*b+1=2^l*u ∧ b%6=1 := by dsimp only [b]; omega
  have small : b<Q H := by
    change Q H=4*3^H*u+1 at qeq
    nlinarith only [tag.1,qeq,Nat.mul_le_mul_right u lim]
  obtain ⟨lo,hi⟩ := cofactor_block (Nat.odd_iff.mpr (show b%2=1 by have := tag.2; omega)) up
    (show 0<l by omega) tag.1
  have gu := below_least prior up low
  have gb := (landing_good l b).mpr (Eq.mpr (congrArg Good lo) gu)
  have out := (landing_good l (3*b)).mp (prior b small tag.2 gb)
  exact ⟨up,low,tag.2,small,lo,hi,Eq.mp (congrArg Good hi) out⟩

private theorem three_gap (H : ℕ) (large : 4≤H) (m : H%6=3 ∨ H%6=2) (prior : Prior (Q H)) :
    Good (mers (E H-3)) := by
  have base := (unit_spec H (by omega)).1
  have ee : 4≤E H := by
    dsimp only [E]
    have h : 0<3^H := by positivity
    omega
  have bound := Nat.pow_le_pow_left (by decide : 2≤3) H
  have rep : 2^(E H-2)=2*2^(E H-3) := by
    conv_lhs => rw [show E H-2=(E H-3)+1 by omega,pow_succ]
    ring
  have cp : 0<2^(E H-3) := by positivity
  rcases m with mod|mod
  · have limit : 2^(H+1)≤12*3^H := by rw [pow_succ]; omega
    have g := (offered H (H+1) large (by omega) limit prior).2.2.2.2.2.2
    have eq : 3^(H+1)*U H-1=2*mers (E H-3) := by dsimp only [mers]; rw [rep] at base; omega
    exact (even_step _).mp (Eq.mp (congrArg Good eq) g)
  · have limit : 2^(H+2)≤12*3^H := by rw [pow_add]; omega
    have g := (offered H (H+2) large (by omega) limit prior).2.2.2.2.2.2
    let v := 2^(E H-4)
    have vp : 0<v := by dsimp only [v]; positivity
    have p2 : 2^(E H-3)=2*v := by
      conv_lhs => rw [show E H-3=(E H-4)+1 by omega,pow_succ]
      dsimp only [v]; ring
    have eq : 3^(H+2)*U H-1=4*(3*v-1) := by
      rw [rep,p2] at base
      rw [show H+2=(H+1)+1 by omega,pow_succ 3 (H+1),
        show 3^(H+1)*3*U H=3*(3^(H+1)*U H) by ring]
      omega
    have twice : 4*(3*v-1)=2*(2*(3*v-1)) := by ring
    rw [eq,twice] at g
    have out := (even_step _).mp ((even_step _).mp g)
    have g2 := (odd_run 1 v vp).mpr out
    change Good (2^(E H-3)-1); rw [p2]; exact g2

theorem switch_ten (n : ℕ) :
    let H := 9+96*n
    landing 10 (3^(E H)-1)=landing 10 (3^(E H-3)-1) := by
  intro H
  have res := lift_H 9 4 (3*n) 3 499 (by decide) (by decide +kernel)
  rw [show 9+2^(4+1)*(3*n)=H by dsimp only [H]; ring] at res
  have size : 3≤E H := by
    dsimp only [E]
    have p : 0<3^H := by positivity
    omega
  exact lifted_pair _ 3 10 499 size (by decide) (by decide) res (by decide) (by decide)

theorem switch_eleven (n : ℕ) :
    let H := 8+192*n
    landing 11 (3^(E H)-1)=landing 11 (3^(E H-3)-1) := by
  intro H
  have res := lift_H 8 5 (3*n) 3 771 (by decide) (by decide +kernel)
  rw [show 8+2^(5+1)*(3*n)=H by dsimp only [H]; ring] at res
  have size : 3≤E H := by
    dsimp only [E]
    have p : 0<3^H := by positivity
    omega
  exact lifted_pair _ 3 11 771 size (by decide) (by decide) res (by decide) (by decide)

theorem offered_good_ten (n : ℕ) (prior : Prior (Q (9+96*n))) : Good (mers (E (9+96*n))) := by
  let H := 9+96*n
  have g := three_gap H (by dsimp [H]; omega) (Or.inl (by dsimp [H]; omega)) prior
  exact (fate _).mpr (meet_good _ _ 10 10 (switch_ten n) ((fate _).mp g))

theorem offered_good_eleven (n : ℕ) (prior : Prior (Q (8+192*n))) : Good (mers (E (8+192*n))) := by
  let H := 8+192*n
  have g := three_gap H (by dsimp [H]; omega) (Or.inr (by dsimp [H]; omega)) prior
  exact (fate _).mpr (meet_good _ _ 11 11 (switch_eleven n) ((fate _).mp g))

end CollatzPostRise
