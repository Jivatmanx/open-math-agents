import CollatzNumericalDescent
import CollatzNumericalResidues
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Large exponents. The external mathematical input is exactly the indicated
specialization of Y. Bugeaud, Compositio Math. 132 (2002), Theorem 3,
https://doi.org/10.1023/A:1015825809661. It is an explicit hypothesis,
not a new Lean axiom. The deductions and the finite range are kernel proofs. -/
namespace CollatzNumericalPowers
open Real CollatzStrongInduction CollatzNumericalResidues

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable def logFactor (t D : ℕ) : ℝ := max
  (log ((t:ℝ)/log ((D:ℝ)^2)+1/log 9)+log (log 8)+0.64)
  (4*log 8)

/-- Bugeaud's bound with m=8, g=1, μ=4, A₁=9, A₂=D², b₁=t, b₂=1.
Here b is any exponent with 8^b dividing the nonzero form. -/
def BugeaudMod8 : Prop := ∀ t D b : ℕ, 2^64≤t → 5≤D → D%2=1 → D<3^t →
  8^b∣9^t-D^2 →
  (b:ℝ)≤67/(log 8)^4*(logFactor t D)^2*log 9*log ((D:ℝ)^2)

private theorem logs : 2<log 8 ∧ log 8<3 ∧ 2<log 9 ∧ log 9<3 := by
  have eight : log 8=(3:ℝ)*log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]; norm_num
  have nine : log 9=(2:ℝ)*log 3 := by
    rw [show (9:ℝ)=3^2 by norm_num,log_pow]; norm_num
  exact ⟨by linarith [log_two_gt_d9],by linarith [log_two_lt_d9],
    by linarith [log_three_gt_d9],by linarith [log_three_lt_d9]⟩

private theorem log_big (t : ℕ) (ht : 2^64≤t) : 32<log (t:ℝ) := by
  have h : (2:ℝ)^64≤t := by exact_mod_cast ht
  have le := Real.log_le_log (by positivity : 0<(2:ℝ)^64) h
  rw [log_pow] at le
  norm_num1 at le
  linarith only [le,log_two_gt_d9]

theorem simple_estimate (paper : BugeaudMod8) (t D w : ℕ)
    (ht : 2^64≤t) (hD : 5≤D) (odd : D%2=1) (lt : D<3^t) (div : 2^w∣9^t-D^2) :
    (w:ℝ)<512*log (D:ℝ)*(log (t:ℝ))^2 := by
  let b := w/3
  have small : 3*b≤w := by dsimp [b]; omega
  have equiv : 8^b=2^(3*b) := (pow_mul 2 3 b).symm
  have dv : 8^b∣9^t-D^2 := equiv ▸ dvd_trans (pow_dvd_pow 2 small) div
  have bound := paper t D b ht hD odd lt dv
  obtain ⟨eL,eH,nL,nH⟩ := logs
  have tL := log_big t ht
  have posT : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have t1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have dL : 1<log (D:ℝ) := by
    have le := log_le_log (by norm_num : (0:ℝ)<5) (show (5:ℝ)≤D by exact_mod_cast hD)
    linarith only [le,log_five_gt_d9]
  have dsq : log ((D:ℝ)^2)=2*log (D:ℝ) := by rw [log_pow]; norm_num
  have pd : 0<log ((D:ℝ)^2) := by linarith
  let bp : ℝ := (t:ℝ)/log ((D:ℝ)^2)+1/log 9
  have pb : 0<bp := by dsimp [bp]; positivity
  have bp_le : bp≤t := by
    have c1 : (t:ℝ)/log ((D:ℝ)^2)≤(t:ℝ)/2 := by
      apply (div_le_iff₀ pd).mpr
      nlinarith only [mul_nonneg posT.le (show 0≤log ((D:ℝ)^2)-2 by linarith)]
    have c2 : (1:ℝ)/log 9≤1/2 := by apply (div_le_iff₀ (by linarith : 0<log 9)).mpr; linarith
    dsimp [bp]; linarith only [c1,c2,t1]
  have lp := log_le_log pb bp_le
  have ll := log_lt_log (by linarith : 0<log 8) eH
  have upper : logFactor t D≤2*log (t:ℝ) := by
    change max (log bp+log (log 8)+0.64) (4*log 8)≤_
    exact max_le (by linarith [log_three_lt_d9]) (by linarith)
  have lower : 0≤logFactor t D := by
    exact le_trans (by linarith : 0≤4*log 8) (le_max_right _ _)
  have coef : (67:ℝ)/(log 8)^4≤67/16 := by
    have g := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) eL.le 4
    apply (div_le_iff₀ (by positivity : 0<(log 8)^4)).mpr
    norm_num1 at g; linarith
  have sq := pow_le_pow_left₀ lower upper 2
  have first := mul_le_mul coef sq (sq_nonneg _) (by norm_num : (0:ℝ)≤67/16)
  have second := mul_le_mul first nH.le (by linarith : 0≤log 9)
    (by positivity : 0≤(67/16:ℝ)*(2*log (t:ℝ))^2)
  have last := mul_le_mul_of_nonneg_right second pd.le
  have bb := le_trans bound last
  rw [dsq] at bb
  have remainder : (w:ℝ)≤3*b+2 := by exact_mod_cast (show w≤3*b+2 by dsimp only [b]; omega)
  have one : 1≤(log (t:ℝ))^2 := by nlinarith only [tL,sq_nonneg (log (t:ℝ)-1)]
  have product := mul_le_mul one dL.le (by norm_num : (0:ℝ)≤1) (by linarith : 0≤(log (t:ℝ))^2)
  nlinarith only [bb,remainder,product]

private theorem poly (n : ℕ) (hn : 64≤n) : 2^23*(n+1)^4<2^n := by
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le hn
  rw [eq]; clear eq
  induction s with
  | zero => decide
  | succ s ih =>
    let b := 64+s
    have ratio := Nat.pow_le_pow_left (show 16*(b+2)≤17*(b+1) by dsimp [b]; omega) 4
    rw [mul_pow,mul_pow] at ratio
    have p : (b+2)^4≤2*(b+1)^4 := by omega
    have gain := Nat.mul_le_mul_left (2^23) p
    change 2^23*(b+1)^4<2^b at ih
    change 2^23*(b+2)^4<2^(b+1)
    rw [pow_succ]; omega

theorem exponential_envelope (k : ℕ) (hk : 2^64≤k) :
    2^22*(log (k:ℝ))^4<(k:ℝ)/2 := by
  have pos : 0<k := by omega
  let b := k.log2
  have b64 : 64≤b := (Nat.le_log2 pos.ne').mpr hk
  have lb : 2^b≤k := Nat.log2_self_le pos.ne'
  have he : 2^23*(b+1)^4<k := lt_of_lt_of_le (poly b b64) lb
  have re : (2:ℝ)^23*((b:ℝ)+1)^4<k := by exact_mod_cast he
  have upper : (k:ℝ)<(2:ℝ)^(b+1) := by exact_mod_cast (Nat.lt_log2_self (n:=k))
  have lj := log_lt_log (by exact_mod_cast pos : 0<(k:ℝ)) upper
  rw [log_pow,Nat.cast_add,Nat.cast_one] at lj
  have lp := log_big k hk
  have bl : 0<(b:ℝ)+1 := by positivity
  have ineq : log (k:ℝ)≤(b:ℝ)+1 := by
    nlinarith only [lj,mul_nonneg bl.le (show 0≤1-log 2 by linarith [log_two_lt_d9])]
  have cmp := pow_le_pow_left₀ (by linarith : 0≤log (k:ℝ)) ineq 4
  norm_num1 at re ⊢; linarith

private theorem dvd_square (x d e : ℕ) (le : d≤x) (div : 2^e∣x+d) :
    2^e∣x^2-d^2 := by
  have h : x^2=d^2+(x+d)*(x-d) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show d+b-d=b by omega]; ring
  rw [h,Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_left div _

theorem large_bound (paper : BugeaudMod8) (k r j u B : ℕ) (hk : 2^64≤k) (hr : 7≤r)
    (bo : B%2=1) (depth : 3^k+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3) :
    ((3*r+j:ℕ):ℝ)<2^22*(log (k:ℝ))^4 ∧ 2*(3*r+j)<k := by
  let L := log (k:ℝ)
  have lp : 32<L := log_big k hk
  have env : 2^22*L^4<(k:ℝ)/2 := exponential_envelope k hk
  have big := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤k by omega)
  have dv1 := dvd_square (3^k) 5 (3*r) (by omega) ⟨u,depth⟩
  have square (n : ℕ) : (3^n)^2=9^n := by rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl
  rw [square] at dv1
  have h1 := simple_estimate paper k 5 (3*r) hk (by decide) (by decide) (by omega) dv1
  change ((3*r:ℕ):ℝ)<512*log 5*L^2 at h1
  have rh : ((3*r:ℕ):ℝ)<2^10*L^2 := by
    nlinarith only [h1,mul_nonneg (show 0≤2-log 5 by linarith [log_five_lt_d9]) (sq_nonneg L)]
  let N := k+2*r-1
  have nlo : k≤N := by dsimp [N]; omega
  have one : 1≤L^2 := by nlinarith only [lp,sq_nonneg (L-1)]
  have sq4 : L^2≤L^4 := by nlinarith only [mul_nonneg (show 0≤L^2-1 by linarith) (sq_nonneg L)]
  have smallr : 3*r<k := by
    have rb : ((3*r:ℕ):ℝ)<k := by nlinarith only [rh,env,sq4,one]
    exact_mod_cast rb
  have nhi : N<2*k := by dsimp [N]; omega
  have nlog := log_lt_log (show 0<(N:ℝ) by exact_mod_cast (show 0<N by omega))
    (show (N:ℝ)<2*k by exact_mod_cast nhi)
  rw [log_mul (by norm_num) (by exact_mod_cast (show k≠0 by omega))] at nlog
  have nl : log (N:ℝ)≤2*L := by
    change log (N:ℝ)<log 2+L at nlog; linarith [log_two_lt_d9]
  obtain ⟨dg,do',dn,ds⟩ := properties k r (by omega) hr
  obtain ⟨b,_,_,id⟩ := valuation_identity k r j u B hr bo depth exitEq
  have dv2 := dvd_square (3^N) (D r) (3*r+j) dn.le ⟨b,id⟩
  rw [square] at dv2
  have hs := simple_estimate paper N (D r) (3*r+j) (by omega) dg do' dn dv2
  have dpos : 0<(D r:ℝ) := by exact_mod_cast (show 0<D r by omega)
  have ld := log_lt_log dpos (show (D r:ℝ)<5*(3:ℝ)^(2*r-1) by exact_mod_cast ds)
  rw [log_mul (by norm_num) (by positivity),log_pow] at ld
  have cp : ((2*r-1:ℕ):ℝ)≤2*(r:ℝ) := by exact_mod_cast (show 2*r-1≤2*r by omega)
  have rp : (7:ℝ)≤r := by exact_mod_cast hr
  have rd : log (D r:ℝ)<4*(r:ℝ) := by
    have times := mul_le_mul cp (show log 3≤(3/2:ℝ) by linarith [log_three_lt_d9])
      (by linarith [log_three_gt_d9]) (by positivity)
    linarith only [ld,times,log_five_lt_d9,rp]
  push_cast at rh
  have dcap : log (D r:ℝ)≤2^11*L^2 := by nlinarith only [rd,rh,sq_nonneg L]
  have nc := log_big N (by omega)
  have squares := pow_le_pow_left₀ (by linarith : 0≤log (N:ℝ)) nl 2
  have combined := mul_le_mul dcap squares (sq_nonneg _) (by positivity : (0:ℝ)≤2^11*L^2)
  have final : ((3*r+j:ℕ):ℝ)<2^22*L^4 := by nlinarith only [hs,combined]
  refine ⟨final,?_⟩
  have finish : 2*((3*r+j:ℕ):ℝ)<k := by linarith only [final,env]
  exact_mod_cast finish

theorem all_branch_powers (paper : BugeaudMod8) (k r j u B : ℕ)
    (hk : 252≤k) (hr : 7≤r) (hj : 2≤j) (bo : B%2=1)
    (depth : 3^k+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3)
    (prior : CollatzNumericalDescent.Prior (2^(2*k-1))) : Good (9*2^(2*k-1)+2) := by
  have bound : 2*(3*r+j)≤k := by
    by_cases small : k<2^64
    · exact (finite_bound k r j u B hk small hr bo depth exitEq).le
    · exact (large_bound paper k r j u B (by omega) hr bo depth exitEq).2.le
  simpa only [Nat.mul_one] using CollatzNumericalDescent.bounded_branch k 1 r j u B hk hr hj
    (by decide) (by decide) good_one bo (by simpa only [Nat.mul_one] using depth) exitEq bound
    (by simpa only [Nat.mul_one] using prior)

end CollatzNumericalPowers
