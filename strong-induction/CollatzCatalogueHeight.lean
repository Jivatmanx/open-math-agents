import CollatzCrossingLog

/-! Specialization to the actual coefficient maximum and to the earlier
score holder. The Matveev hypothesis is precisely the external analytic input. -/
namespace CollatzCatalogueHeight
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzFirstCrossing
open CollatzCrossingLog CollatzRunVisitors

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem actual_matveev (K c r u q R : ℕ) (pk : 0<K) (pu : 0<u) (pr : 0<R)
    (qf : 3*q+1=2^(2*K)) (cut : q≤128*R)
    (shape : landing c (X K)+1=2^r*u) (above : ∀ i≤c, R≤landing i (X K)) :
    let e := 2*K
    let p := oddCount c (X K)
    let M := max (c+r+3) (e+p)
    let Λ := form e c r u p
    (-(2:ℝ)^39*(1+Real.log u)*(1+Real.log M)<Real.log Λ) →
      (e:ℝ)<2^42*(1+Real.log u)*(1+Real.log (e+c:ℕ)) := by
  intro e p M Λ mat
  let N := e+c
  have en : 1≤N := by dsimp only [N,e]; omega
  have pn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ur : (1:ℝ)≤u := by exact_mod_cast pu
  have rp : (0:ℝ)<R := by exact_mod_cast pr
  have size := origin_size K c r u R pk pu pr shape above
  change 0<Λ ∧ Λ≤(1+(p:ℝ)/3)/R at size
  have small : (2:ℝ)^e≤768*R := by
    exact_mod_cast (show 2^e≤768*R by change 3*q+1=2^e at qf; omega)
  have pc : p≤c := odds_le _ _
  have next : 1+p≤N := by dsimp only [N,e]; omega
  have nr : (1:ℝ)+p≤N := by exact_mod_cast next
  have n1 : (1+(p:ℝ)/3)≤N := by have nn := Nat.cast_nonneg p (α:=ℝ); linarith
  have up1 := (le_div_iff₀ rp).mp size.2
  have hi : Λ≤768*(N:ℝ)/2^e := (le_div_iff₀ (by positivity)).mpr (by
    have m := mul_le_mul_of_nonneg_left small size.1.le
    nlinarith only [m,up1,n1])
  have coef : M≤3*N := coefficient_size K c r u pk pu shape
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by dsimp only [M]; omega)
  have logs := Real.log_le_log mp (show (M:ℝ)≤3*N by exact_mod_cast coef)
  have scale : 0≤(2:ℝ)^39*(1+Real.log u) := by
    have h := Real.log_nonneg ur; positivity
  have lower := mul_le_mul_of_nonneg_left (show 1+Real.log M≤1+Real.log (3*(N:ℝ)) by linarith) scale
  exact effective_from_matveev e N u Λ en pu size.1 hi (by linarith only [lower,mat])

theorem small_height (H e u : ℕ) (large : 11≤H) (ef : e=2+2*3^H)
    (pu : 0<u) (cap : u≤2^(2*H+22)) : 1+Real.log u≤4*Real.log e := by
  have ur : (0:ℝ)<u := by exact_mod_cast pu
  have hr : (0:ℝ)≤H := Nat.cast_nonneg _
  have h1 := Real.log_le_log ur (show (u:ℝ)≤2^(2*H+22) by exact_mod_cast cap)
  rw [Real.log_pow] at h1
  push_cast at h1
  have ne : (3:ℕ)^H≤e := by omega
  have h2 := Real.log_le_log (by positivity : 0<(3:ℝ)^H) (show (3:ℝ)^H≤e by exact_mod_cast ne)
  rw [Real.log_pow] at h2
  have gap := Real.one_sub_inv_le_log_of_pos (x:=(3:ℝ)/2) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at gap
  norm_num at gap
  have ah : (2:ℝ)*H+22≤4*H := by exact_mod_cast (show 2*H+22≤4*H by omega)
  have h3 := mul_le_mul_of_nonneg_right ah (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have big : (11:ℝ)≤H := by exact_mod_cast large
  have h4 := mul_le_mul_of_nonneg_left gap hr
  nlinarith only [h1,h2,h3,h4,big]

private theorem power_scale (k : ℕ) (big : 64≤k) : 2^45*(k+1)^2≤2^k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le big
  clear big
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show 64+(n+1)=(64+n)+1 by omega,pow_succ 2 (64+n)]
    nlinarith only [ih,Nat.zero_le n,Nat.zero_le (n*n)]

/-- This is an implication about an actual certified earlier clock T.
For e >= 2^64 it gives T > exp(e/(2^45 log e)). -/
theorem earlier_clock (e B T u : ℕ) (large : 2^64≤e) (size : e+B≤17*e+7*T)
    (height : 1+Real.log u≤4*Real.log e)
    (estimate : (e:ℝ)<2^42*(1+Real.log u)*(1+Real.log (e+B:ℕ))) :
    Real.exp ((e:ℝ)/(2^45*Real.log e))<(T:ℝ) := by
  let n := e.log2
  have ep : 0<e := by omega
  have er : (0:ℝ)<e := by exact_mod_cast ep
  have lp : 0<Real.log e := Real.log_pos (by exact_mod_cast (show 1<e by omega))
  have nbig : 64≤n := (Nat.le_log2 ep.ne').mpr large
  have bin := (power_scale n nbig).trans (Nat.log2_self_le ep.ne')
  have steps := Real.log_le_log er (show (e:ℝ)≤2^(n+1) by exact_mod_cast (Nat.lt_log2_self (n:=e)).le)
  rw [Real.log_pow] at steps
  push_cast at steps
  have l2 := Real.log_le_sub_one_of_pos (x:=2) (by norm_num)
  norm_num at l2
  have nv : 0≤(n:ℝ)+1 := by positivity
  have top := steps.trans ((mul_le_mul_of_nonneg_left l2 nv).trans_eq (mul_one _))
  have square := pow_le_pow_left₀ lp.le top 2
  have b : (2:ℝ)^45*((n:ℝ)+1)^2≤e := by exact_mod_cast bin
  let a := (e:ℝ)/(2^45*Real.log e)
  have denom : 0<(2:ℝ)^45*Real.log e := by positivity
  have scale : Real.log e≤a := (le_div_iff₀ denom).mpr (by nlinarith only [square,b])
  have upper : (e:ℝ)≤Real.exp a := (Real.log_le_iff_le_exp er).mp scale
  have large' := Real.log_le_log (by positivity : (0:ℝ)<2^64) (show (2:ℝ)^64≤e by exact_mod_cast large)
  rw [Real.log_pow] at large'
  have half := Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)
  have lg24 := Real.log_le_sub_one_of_pos (x:=24) (by norm_num)
  norm_num at large' half lg24
  have margin : 1+Real.log 24≤a := by linarith
  by_contra! small
  change (T:ℝ)≤Real.exp a at small
  have sz : ((e+B:ℕ):ℝ)≤17*e+7*T := by exact_mod_cast size
  have nn : (0:ℝ)<(e+B:ℕ) := by exact_mod_cast (show 0<e+B by omega)
  have h := Real.log_le_log nn (show ((e+B:ℕ):ℝ)≤24*Real.exp a by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
  have logN := Real.log_nonneg (show (1:ℝ)≤(e+B:ℕ) by exact_mod_cast (show 1≤e+B by omega))
  have mult := mul_le_mul_of_nonneg_right height (show 0≤1+Real.log (e+B:ℕ) by linarith)
  have cap := mul_le_mul_of_nonneg_left (show 1+Real.log (e+B:ℕ)≤2*a by linarith) lp.le
  have identity : a*(2^45*Real.log e)=(e:ℝ) := div_mul_cancel₀ _ denom.ne'
  nlinarith only [estimate,mult,cap,identity]

/-- Applied to the actual holder j of the catalogue maximum C. The
first-hit proof is returned together with the explicit lower bound. -/
theorem small_run_forces_holder (H K q c r u C L j τ : ℕ)
    (hH : 11≤H) (kf : K=3^H+1) (large : 2^64≤2*K) (qf : 3*q+1=2^(2*K))
    (jj : j<K) (date : CollatzLatePowers.FirstHit (X j) τ)
    (holder : CollatzBalancedDeadline.score (4*j) (X j) τ=(C:ℤ))
    (sz : X K≤2^L) (length : L≤2*(2*K))
    (earliest : ∀ i<c, ¬CollatzBalancedDeadline.Cross (4*K) C i (X K))
    (above : ∀ i≤c, (q+127)/128≤landing i (X K))
    (small : landing c (X K)≤4*((q+127)/128))
    (run : 2*K-2*H-22≤r) (pu : 0<u) (shape : landing c (X K)+1=2^r*u) :
    let p := oddCount c (X K)
    let M := max (c+r+3) (2*K+p)
    (-(2:ℝ)^39*(1+Real.log u)*(1+Real.log M)<Real.log (form (2*K) c r u p)) →
    CollatzLatePowers.FirstHit (X j) τ ∧ Real.exp ((2*K:ℕ)/(2^45*Real.log (2*K:ℕ)))<(τ:ℝ) := by
  intro p M mat
  let R := (q+127)/128
  let B := CollatzBalancedDeadline.bound (4*K) C L
  have pk : 0<K := by omega
  have power := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤2*K by omega)
  have Rbig : 2≤R := by dsimp only [R]; omega
  have xp : 0<X K := by
    have a := native_form K
    have b := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) (show 1≤K by omega)
    omega
  have clock : c≤B := by
    by_contra! bad
    apply earliest B bad
    apply CollatzBalancedDeadline.cross_by_deadline (4*K) C L (X K) B xp sz (le_refl _)
    intro i fit
    have h : R≤landing i (X K) := above i (by omega)
    omega
  have cap : C≤4*j+2*oddCount τ (X j)-τ := by
    dsimp only [CollatzBalancedDeadline.score] at holder; omega
  have bd : B≤8*L+7*τ := catalogue_bound K C L τ j cap jj
  have ht := small_odd_core H (2*K) q (landing c (X K)) r u (by omega) (by omega) qf small run shape
  have lg := small_height H (2*K) u hH (by omega) pu ht
  have est := actual_matveev K c r u q R pk pu (by omega) qf (by dsimp only [R]; omega) shape above mat
  exact ⟨date,earlier_clock (2*K) c τ u large (by omega) lg est⟩

end
end CollatzCatalogueHeight
