import CollatzFirstCrossing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact log identity and elementary deductions. The final estimate takes
the explicitly displayed Matveev bound as an external theorem hypothesis. -/
namespace CollatzCrossingLog
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue
open CollatzFirstCrossing CollatzRunVisitors

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable def err : ℕ → ℕ → ℝ
  | 0,_ => 0
  | t+1,x => (if x%2=0 then 0 else Real.log (1+1/(3*(x:ℝ)))) + err t (shortcut x)

noncomputable def form (e c r u p : ℕ) : ℝ :=
  ((c:ℝ)+r+3)*Real.log 2+Real.log u-((e:ℝ)+p)*Real.log 3

private theorem one_step (x : ℕ) (px : 0<x) :
    Real.log 2+Real.log (shortcut x:ℝ)=Real.log (x:ℝ)+(x%2:ℕ)*Real.log 3+
      (if x%2=0 then 0 else Real.log (1+1/(3*(x:ℝ)))) := by
  have py : 0<(shortcut x:ℝ) := by exact_mod_cast CollatzLateBase.step_pos px
  have pr : 0<(x:ℝ) := by exact_mod_cast px
  by_cases ev : x%2=0
  · have h : 2*shortcut x=x := by rw [shortcut,if_pos ev]; omega
    have hr : 2*(shortcut x:ℝ)=(x:ℝ) := by exact_mod_cast h
    have logs := congrArg Real.log hr
    rw [Real.log_mul (by norm_num) py.ne'] at logs
    simpa [ev] using logs
  · have od : x%2=1 := by omega
    have h : 2*shortcut x=3*x+1 := by rw [shortcut,if_neg ev]; omega
    have hr : 2*(shortcut x:ℝ)=3*(x:ℝ)+1 := by exact_mod_cast h
    have split : 3*(x:ℝ)+1=(3*(x:ℝ))*(1+1/(3*(x:ℝ))) := by field_simp
    have logs := congrArg Real.log (hr.trans split)
    rw [Real.log_mul (by norm_num) py.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) pr.ne'] at logs
    rw [if_neg ev,od]; push_cast; linarith

theorem product_log (t x : ℕ) (pos : 0<x) :
    (t:ℝ)*Real.log 2 + Real.log (landing t x:ℝ) =
      Real.log (x:ℝ) + (oddCount t x:ℝ)*Real.log 3 + err t x := by
  induction t generalizing x with
  | zero => simp [landing,oddCount,err]
  | succ t ih =>
    have h := ih (shortcut x) (CollatzLateBase.step_pos pos)
    have one := one_step x pos
    rw [landing,oddCount,err]; push_cast; linarith

theorem error_bound (t x R : ℕ) (pr : 0<R) (above : ∀ i<t, R≤landing i x) :
    err t x≤(oddCount t x:ℝ)/(3*(R:ℝ)) := by
  induction t generalizing x with
  | zero => simp [err,oddCount]
  | succ t ih =>
    have h := ih (shortcut x) (fun i fit => above (i+1) (by omega))
    have rx : (R:ℝ)≤x := by exact_mod_cast above 0 (by omega)
    have pos : 0<(R:ℝ) := by exact_mod_cast pr
    rw [err,oddCount]
    by_cases ev : x%2=0
    · simpa [ev] using h
    · have od : x%2=1 := by omega
      have px : 0<(x:ℝ) := lt_of_lt_of_le pos rx
      have lu := Real.log_le_sub_one_of_pos (x:=1+1/(3*(x:ℝ))) (by positivity)
      have cmp : 1/(3*(x:ℝ))≤1/(3*(R:ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      rw [if_neg ev,od]; push_cast; rw [add_div]; linarith

theorem origin_log (K c r u : ℕ) (pk : 0<K) (pu : 0<u) :
    let e := 2*K
    let x := X K
    let Y := landing c x
    let p := oddCount c x
    Y+1=2^r*u → form e c r u p =
      Real.log (1-1/(3:ℝ)^e) + Real.log (1+1/(Y:ℝ)) + err c x := by
  intro e x Y p shape
  have high : 8*x+1=3^e := by dsimp only [e,x]; rw [pow_mul]; exact native_form K
  have kp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤e by dsimp only [e]; omega)
  have xp : 0<x := by omega
  have yp : 0<Y := CollatzLateBase.land_pos _ xp
  have Xp : 0<(x:ℝ) := by exact_mod_cast xp
  have Yp : 0<(Y:ℝ) := by exact_mod_cast yp
  have Up : 0<(u:ℝ) := by exact_mod_cast pu
  have eu : 1<(3:ℝ)^e := by exact_mod_cast (show 1<(3:ℕ)^e by omega)
  have eu0 : 0<(3:ℝ)^e := by positivity
  have tiny : 0<1-1/(3:ℝ)^e := sub_pos.mpr ((div_lt_iff₀ eu0).mpr (by linarith))
  have nr : (8:ℝ)*x+1=3^e := by exact_mod_cast high
  have sr : (Y:ℝ)+1=2^r*u := by exact_mod_cast shape
  have un : (8:ℝ)*x=3^e*(1-1/(3:ℝ)^e) := by
    rw [mul_sub,mul_one,mul_one_div_cancel eu0.ne']; linarith
  have dn : (2:ℝ)^r*u=Y*(1+1/(Y:ℝ)) := by
    rw [←sr,mul_add,mul_one,mul_one_div_cancel Yp.ne']
  have L0 := congrArg Real.log un
  rw [Real.log_mul (by norm_num) Xp.ne',Real.log_mul eu0.ne' tiny.ne',
      Real.log_pow,show (8:ℝ)=2^3 by norm_num,Real.log_pow] at L0
  have L1 := congrArg Real.log dn
  rw [Real.log_mul (by positivity) Up.ne',Real.log_pow,
    Real.log_mul Yp.ne' (by positivity)] at L1
  have path := product_log c x xp
  change (c:ℝ)*Real.log 2+Real.log (Y:ℝ)=Real.log (x:ℝ)+(p:ℝ)*Real.log 3+err c x at path
  dsimp only [form]; push_cast at L0; linarith

theorem origin_size (K c r u R : ℕ) (pk : 0<K) (pu : 0<u) (pr : 0<R) :
    let e := 2*K
    let x := X K
    let Y := landing c x
    let p := oddCount c x
    Y+1=2^r*u → (∀ i≤c, R≤landing i x) →
      0<form e c r u p ∧ form e c r u p≤(1+(p:ℝ)/3)/R := by
  intro e x Y p sh above
  have gap := origin_gap K c r u sh
  have hi : 3^(e+p)<2^(c+r+3)*u := by
    change 2^(c+r+3)*u=3^(e+p)+7*3^p+_ at gap
    have pos : 0<3^p := by positivity
    omega
  have hr : (3:ℝ)^(e+p)<(2:ℝ)^(c+r+3)*u := by exact_mod_cast hi
  have up : 0<(u:ℝ) := by exact_mod_cast pu
  have positive := Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) up.ne',Real.log_pow,Real.log_pow] at positive
  push_cast at positive
  have value : 0<form e c r u p := by dsimp only [form]; linarith
  refine ⟨value,?_⟩
  rw [origin_log K c r u pk pu sh]
  have rx : (R:ℝ)≤Y := by exact_mod_cast above c (le_refl _)
  have Rp : 0<(R:ℝ) := by exact_mod_cast pr
  have Yp : 0<(Y:ℝ) := lt_of_lt_of_le Rp rx
  have epos : 1<(3:ℝ)^e := one_lt_pow₀ (by norm_num) (by dsimp only [e]; omega)
  have tiny : 0<1-1/(3:ℝ)^e := sub_pos.mpr ((div_lt_iff₀ (by positivity : 0<(3:ℝ)^e)).mpr (by linarith))
  have neg := Real.log_nonpos tiny.le (sub_le_self _ (by positivity))
  have one := Real.log_le_sub_one_of_pos (x:=1+1/(Y:ℝ)) (by positivity)
  have cmp := one_div_le_one_div_of_le Rp rx
  have errs := error_bound c x R pr (fun i fi => above i fi.le)
  change err c x≤(p:ℝ)/(3*R) at errs
  rw [add_div,div_div]
  linarith

private theorem binary_height (c x : ℕ) : landing c x+1≤2^c*(x+1) := by
  induction c generalizing x with
  | zero => simp [landing]
  | succ c ih =>
    have step : shortcut x+1≤2*(x+1) := by dsimp only [shortcut]; split <;> omega
    rw [landing,pow_succ]
    exact (ih (shortcut x)).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2^c) step)

theorem coefficient_size (K c r u : ℕ) (pk : 0<K) (pu : 0<u)
    (shape : landing c (X K)+1=2^r*u) :
    max (c+r+3) (2*K+oddCount c (X K))≤3*(2*K+c) := by
  let e := 2*K
  have h : 8*X K+1=3^e := by dsimp only [e]; rw [pow_mul]; exact native_form K
  have comp := Nat.pow_le_pow_left (by decide : 3≤4) e
  have size : X K+1≤2^(2*e) := by rw [pow_mul]; change _≤4^e; omega
  have b := Nat.mul_le_mul_left (2^c) size
  have y := binary_height c (X K)
  rw [←pow_add] at b
  have lo := Nat.mul_le_mul_left (2^r) (show 1≤u by omega)
  have rcap : r≤c+2*e := by
    by_contra! bad
    have v := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) bad
    omega
  have p := odds_le c (X K)
  dsimp only [e] at rcap
  by_cases tiny : 2*K+c<3
  · have k : K=1 := by omega
    have z : c=0 := by omega
    subst K; subst c
    change 1+1=2^r*u at shape
    have rl : r≤1 := by
      by_contra! bad
      have v := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤r by omega)
      omega
    simp [oddCount]; omega
  · omega

/-- The one external inequality below is Matveev, Corollary 2.3,
specialized to the positive rational integers 2, 3 and u (omit u=1).
No linear-independence assumption is required. -/
theorem effective_from_matveev (e N u : ℕ) (Λ : ℝ) (pn : 1≤N) (pu : 1≤u) (pos : 0<Λ)
    (upper : Λ≤768*(N:ℝ)/(2:ℝ)^e)
    (matveev : -(2:ℝ)^39*(1+Real.log u)*(1+Real.log (3*(N:ℝ)))<Real.log Λ) :
    (e:ℝ)<2^42*(1+Real.log u)*(1+Real.log N) := by
  have nr : (1:ℝ)≤N := by exact_mod_cast pn
  have ur : (1:ℝ)≤u := by exact_mod_cast pu
  have np : 0<(N:ℝ) := by linarith
  have logN := Real.log_nonneg nr
  have logU := Real.log_nonneg ur
  have a := Real.log_le_sub_one_of_pos (x:=3) (by norm_num)
  have b := Real.log_le_sub_one_of_pos (x:=768) (by norm_num)
  have h2 := Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)
  norm_num at a b h2
  have l := Real.log_le_log pos upper
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) np.ne'] at l
  rw [Real.log_mul (by norm_num) np.ne'] at matveev
  have fac : 0≤1+Real.log u := by linarith
  have major := mul_le_mul_of_nonneg_left (show 1+Real.log 3+Real.log N≤3*(1+Real.log N) by linarith) fac
  have prod := mul_nonneg logU logN
  have lb := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg e : (0:ℝ)≤e)
  nlinarith only [l,matveev,major,prod,lb,b,logN,logU]

end CollatzCrossingLog
