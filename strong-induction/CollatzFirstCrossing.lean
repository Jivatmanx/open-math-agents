import CollatzVisitorClocks
import CollatzElapsedCutoff

/-! Dyadic location of a genuine new score level. All exponents here are
natural numbers, with the strict inequalities expressed using integers. -/
namespace CollatzFirstCrossing
open CollatzStrongInduction CollatzExactDepth CollatzBalancedDeadline
open CollatzNormalizedCatalogue CollatzVisitorClocks CollatzRunVisitors

set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- A positive-clock crossing starts with an odd predecessor. The new state
lies strictly between 3/4 and 1 times its dyadic upper endpoint. -/
theorem crossing_step (A C t x : ℕ) (positive : 0<x)
    (before : ¬Cross A C t x) (after : Cross A C (t+1) x) :
    let z := landing t x
    let y := landing (t+1) x
    let J := A+2*oddCount (t+1) x-(C+(t+1))
    z%2=1 ∧ 2*y=3*z+1 ∧ y%3=2 ∧ 0<J ∧
      3*2^J<4*y ∧ y<2^J ∧ A+2*oddCount (t+1) x=C+(t+1)+J := by
  intro z y J
  obtain ⟨val,cnt⟩ := clocks t 1 x
  change y=shortcut z at val
  change oddCount (t+1) x=oddCount t x+(z%2+0) at cnt
  have zp : 0<z := CollatzLateBase.land_pos t positive
  have yp : 0<y := CollatzLateBase.land_pos (t+1) positive
  change ¬ C+t+z.log2<A+2*oddCount t x at before
  change C+(t+1)+y.log2<A+2*oddCount (t+1) x at after
  have odd : z%2=1 := by
    by_contra! no
    have ev : z%2=0 := by omega
    have even : z=2*y := by rw [val,shortcut,if_pos ev]; omega
    rw [even,Nat.log2_two_mul yp.ne'] at before
    omega
  have step : 2*y=3*z+1 := by rw [val,shortcut,if_neg (by omega)]; omega
  have upper : y<2^J := (Nat.log2_lt yp.ne').mp (by dsimp only [J]; omega)
  have jp : 0<J := by dsimp only [J]; omega
  have lower : 2^(J-1)≤z := (Nat.le_log2 zp.ne').mp (by dsimp only [J]; omega)
  have pw : 2^J=2^(J-1)*2 := by conv_lhs => rw [show J=(J-1)+1 by omega,pow_succ]
  exact ⟨odd,step,by omega,jp,by omega,upper,by dsimp only [J]; omega⟩

private theorem split (e k : ℕ) (fit : k≤e) : 2^e=2^k*2^(e-k) := by
  rw [←pow_add,show k+(e-k)=e by omega]

/-- The entire previously constructed interval lies in the dyadic gap. -/
theorem excluded_strip (e q y J : ℕ) (fit : 10≤e) (qf : 3*q+1=2^e)
    (lower : 3*2^J<4*y) (upper : y<2^J) : ¬(q≤128*y ∧ 120*y<q) := by
  rintro ⟨lo,hi⟩
  let D := 2^(e-10)
  have ef : 2^e=1024*D := split e 10 fit
  have dp : 0<D := by dsimp only [D]; positivity
  have small : 2^(e-9)=2*D := by
    rw [show e-9=1+(e-10) by omega,pow_add]; rfl
  have big : 2^(e-8)=4*D := by
    rw [show e-8=2+(e-10) by omega,pow_add]; rfl
  by_cases le : J≤e-9
  · have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le; omega
  · have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e-8≤J by omega); omega

theorem cutoff_formula (e q : ℕ) (fit : 8≤e) (even : e%2=0) (qf : 3*q+1=2^e) :
    3*((q+127)/128)=2^(e-7)+1 := by
  let j := (e-8)/2
  have odd : e-7=2*j+1 := by dsimp only [j]; omega
  have r := (((by decide : 2^2 ≡ 1 [MOD 3]).pow j).mul_right 2)
  have residue : 2^(e-7)%3=2 := by
    rw [odd,pow_succ,pow_mul]; simpa only [Nat.ModEq,one_pow,one_mul] using r
  have ef : 2^e=128*2^(e-7) := split e 7 (by omega)
  omega

/-- The predecessor cutoff sharpens the lower edge. Below 4R exactly one
dyadic band remains, with a strict integer upper edge as well. -/
theorem cutoff_band (e q y z J : ℕ) (fit : 10≤e) (even : e%2=0) (qf : 3*q+1=2^e)
    (prev : (q+127)/128≤z) (st : 2*y=3*z+1) (res : y%3=2)
    (lo : 3*2^J<4*y) (hi : y<2^J) :
    3*2^(e-9)+2≤y ∧ e-7≤J ∧
    (y≤4*((q+127)/128) → J=e-7 ∧ y≤2^(e-7)-3) := by
  let R := (q+127)/128
  let D := 2^(e-7)
  have rf : 3*R=D+1 := cutoff_formula e q (by omega) even qf
  change R≤z at prev
  have d2 : D=2*2^(e-8) := by
    dsimp only [D]; rw [show e-7=1+(e-8) by omega,pow_add]; rfl
  have d4 : D=4*2^(e-9) := by
    dsimp only [D]; rw [show e-7=2+(e-9) by omega,pow_add]; rfl
  have jl : e-7≤J := by
    by_contra! bad
    have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show J≤e-8 by omega)
    omega
  have cmp : D≤2^J := Nat.pow_le_pow_right (by decide) jl
  refine ⟨by omega,jl,?_⟩
  intro ycap
  change y≤4*R at ycap
  have dm : 8≤D := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤e-7 by omega)
  have exactJ : J=e-7 := by
    by_contra! ne
    have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show (e-7)+1≤J by omega)
    rw [pow_succ] at pw
    change D*2≤2^J at pw
    omega
  rw [exactJ] at hi
  change y<D at hi
  exact ⟨exactJ,by change y≤D-3; omega⟩

theorem small_ancestor (q y r u : ℕ) (prior : CollatzTriplingCertificate.Prior q)
    (pos : 0<u) (v : 3≤r) (top : y≤3*((q+127)/128)-4) (rep : y+1=3^r*u) :
    128*(2^r*u-1)<q ∧ Good y := by
  obtain ⟨s,sr⟩ := Nat.exists_eq_add_of_le v
  have gp := Nat.pow_le_pow_left (by decide : 2≤3) s
  have ratio : 27*2^r≤8*3^r := by rw [sr,pow_add 2 3,pow_add 3 3]; omega
  have mul := Nat.mul_le_mul_right u ratio
  have positive : 0<2^r*u := by positivity
  have rr : 0<3^r*u := by positivity
  have cut : 128*(2^r*u-1)<q := by
    have linear : 27*(2^r*u)≤8*(y+1) := by nlinarith only [mul,rep]
    have big := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) v
    have b := Nat.mul_le_mul_right u big
    omega
  have lower := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) v)
  have g := CollatzTriplingCertificate.below_least prior (show 0<2^r*u-1 by omega) cut
  have land := (CollatzMersenneShadow.climb r u pos).1
  rw [←rep,Nat.add_sub_cancel] at land
  exact ⟨cut,land ▸ (landing_good _ _).mp g⟩

theorem native_form (K : ℕ) : 8*X K+1=9^K := by
  let z := 9^K/8
  have md := (by decide : 9 ≡ 1 [MOD 8]).pow K
  change 9^K%8=1^K%8 at md
  rw [one_pow] at md
  change 9^K%8=1 at md
  have rep := Nat.mod_add_div (9^K) 8
  rw [md] at rep
  change 1+8*z=9^K at rep
  change 8*((9^K-1)/8)+1=9^K
  rw [←rep]; omega

/-- The exact surplus over the odd power proves positivity, and hence also
nonvanishing, of the real logarithmic form before using any height estimate. -/
theorem origin_gap (K c r u : ℕ) (shape : landing c (X K)+1=2^r*u) :
    let p := oddCount c (X K)
    2^(c+r+3)*u=3^(2*K+p)+7*3^p+8*rem c (X K) := by
  intro p
  have first : 8*X K+1=3^(2*K) := by rw [pow_mul]; exact native_form K
  have raw := shifted c (X K)
  rw [shape] at raw
  change 2^c*(2^r*u)=3^p*(X K+1)+rem c (X K) at raw
  rw [pow_add 2 (c+r),pow_add 2 c,pow_add 3 (2*K)]
  nlinarith only [congrArg (fun n : ℕ => 8*n) raw,congrArg (fun n : ℕ => 3^p*n) first]

theorem catalogue_bound (K C L h j : ℕ) (cap : C≤4*j+2*oddCount h (X j)-h) (jj : j<K) :
    bound (4*K) C L≤8*L+7*h := by
  have count := odds_le h (X j)
  dsimp only [bound]; omega

theorem small_odd_core (H e q Y r u : ℕ) (fit : 8≤e) (even : e%2=0) (qf : 3*q+1=2^e)
    (cap : Y≤4*((q+127)/128)) (long : e-2*H-22≤r) (rep : Y+1=2^r*u) :
    u≤2^(2*H+22) := by
  have rf := cutoff_formula e q fit even qf
  have s : 2^e=128*2^(e-7) := split e 7 (by omega)
  have pos : 0<2^(e-7) := by positivity
  have hi : 2^r*u≤2^e := by omega
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e≤r+(2*H+22) by omega)
  rw [pow_add] at p
  exact Nat.le_of_mul_le_mul_left (hi.trans p) (by positivity)

end CollatzFirstCrossing
