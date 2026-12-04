import CollatzExactDepth
import Mathlib.GroupTheory.OrderOfElement

/-! The valuation identity and the finite exponent range modulo 2^128. -/
namespace CollatzNumericalResidues

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def D (r : ℕ) := 5*3^(2*r-1)-8^r

theorem factor (r : ℕ) (hr : 1≤r) :
    9^r=3*3^(2*r-1) ∧ 8^r≤3*3^(2*r-1) ∧ D r+8^r=5*3^(2*r-1) := by
  have id : 9^r=3*3^(2*r-1) := by
    change (3^2)^r=3^1*3^(2*r-1)
    rw [←pow_mul,←pow_add,show 1+(2*r-1)=2*r by omega]
  have small := Nat.pow_le_pow_left (by decide : 8≤9) r
  rw [id] at small
  exact ⟨id,small,by unfold D; omega⟩

theorem properties (k r : ℕ) (hk : 252≤k) (hr : 7≤r) :
    5≤D r ∧ (D r)%2=1 ∧ D r<3^(k+2*r-1) ∧ D r<5*3^(2*r-1) := by
  obtain ⟨_,le,id⟩ := factor r (by omega)
  have big := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤2*r-1 by omega)
  have odd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=2*r-1))
  have even : 2∣8^r := dvd_trans (by decide : 2∣8) (dvd_pow_self 8 (by omega))
  have pos : 0<8^r := by positivity
  have strict : D r<5*3^(2*r-1) := by omega
  have pk := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤k by omega)
  have mul := Nat.mul_le_mul_right (3^(2*r-1)) (show 5≤3^k by omega)
  rw [show k+2*r-1=k+(2*r-1) by omega,pow_add]
  exact ⟨by omega,by omega,by omega,strict⟩

/-- The odd quotient exhibits the precise valuation of the second form. -/
theorem valuation_identity (k r j u B : ℕ) (hr : 7≤r) (bo : B%2=1)
    (depth : 3^k+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3) :
    ∃ b, B=3*b ∧ b%2=1 ∧ 3^(k+2*r-1)+D r=2^(3*r+j)*b := by
  obtain ⟨fact,_,dd⟩ := factor r (by omega)
  rw [fact,Nat.mul_assoc] at exitEq
  have dz : 3∣2^j*B := by omega
  have co : Nat.Coprime 3 (2^j) := (by decide : Nat.Coprime 3 2).pow_right j
  obtain ⟨b,eq⟩ := co.dvd_of_dvd_mul_left dz
  rw [eq] at bo exitEq
  have shifted : 3^(2*r-1)*u=2^j*b+1 := by nlinarith only [exitEq]
  have eight : 8^r=2^(3*r) := (pow_mul 2 3 r).symm
  rw [eight] at dd
  refine ⟨b,eq,by omega,?_⟩
  rw [show k+2*r-1=k+(2*r-1) by omega,pow_add,pow_add]
  nlinarith only [dd,congrArg (fun z : ℕ => 3^(2*r-1)*z) depth,
    congrArg (fun z : ℕ => 2^(3*r)*z) shifted]

private abbrev M : ℕ := 2^128
private abbrev Period : ℕ := 2^126

/-- Bounded square and multiply avoids constructing 3^e outside the modulus. -/
private def fast : ℕ → ℕ → ℕ → ℕ
  | 0,_,m => 1%m
  | j+1,e,m => ((fast j (e/2) m)^2*3^(e%2))%m

private theorem fast_ok (j e m : ℕ) (lt : e<2^j) : 3^e ≡ fast j e m [MOD m] := by
  induction j generalizing e with
  | zero =>
    have eq : e=0 := by simpa using lt
    simp [eq,fast,Nat.ModEq]
  | succ j ih =>
    have small : e/2<2^j := by rw [pow_succ] at lt; omega
    have rep : 3^e=(3^(e/2))^2*3^(e%2) := by rw [←pow_mul,←pow_add]; congr 1; omega
    change 3^e%m=(((fast j (e/2) m)^2*3^(e%2))%m)%m
    rw [Nat.mod_mod,rep]
    exact ((ih (e/2) small).pow 2).mul_right _

private theorem zvalue (e n : ℕ) (small : e<2^128) (res : fast 128 e M ≡ n [MOD M]) :
    (3:ZMod M)^e=(n:ZMod M) := by
  have val := (ZMod.natCast_eq_natCast_iff _ _ M).mpr ((fast_ok 128 e M small).trans res)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using val

private theorem order128 : orderOf (3:ZMod M)=Period := by
  apply orderOf_eq_prime_pow (p:=2) (n:=125)
  · have val := zvalue (2^125) (1+2^127) (by decide) (by decide +kernel)
    have ne : ((1+2^127:ℕ):ZMod M)≠1 := by decide +kernel
    exact fun eq => ne (val.symm.trans eq)
  · exact zvalue (2^(125+1)) 1 (by decide) (by decide +kernel)

private theorem distinguish (i e c : ℕ) (strict : i<e) (small : e<Period)
    (tag : (fast 128 e M+c)%M=0) : ¬M∣3^i+c := by
  intro bad
  have fit : e<2^128 := small.trans (by decide : Period<2^128)
  have q := (fast_ok 128 e M fit).add_right c
  change (3^e+c)%M=(fast 128 e M+c)%M at q
  rw [tag] at q
  have emm : 3^e+c ≡ 0 [MOD M] := by simpa [Nat.ModEq] using q
  have coincide := Nat.ModEq.add_right_cancel' c ((Nat.modEq_zero_iff_dvd.mpr bad).trans emm.symm)
  have z := (ZMod.natCast_eq_natCast_iff _ _ M).mpr coincide
  change ((3^i:ℕ):ZMod M)=((3^e:ℕ):ZMod M) at z
  simp only [Nat.cast_pow,Nat.cast_ofNat] at z
  have left : i∈Set.Iio (orderOf (3:ZMod M)) := by change i<_; rw [order128]; omega
  have right : e∈Set.Iio (orderOf (3:ZMod M)) := by change e<_; rwa [order128]
  have same := pow_injOn_Iio_orderOf left right z
  omega

theorem minus_five (k : ℕ) (hk : k<2^64) : ¬2^128∣3^k+5 :=
  distinguish k 59930493686213881229763289467710881035 5 (by omega) (by decide) (by decide +kernel)

private def exponent (i : ℕ) := ([
  44425873533225924426205168775463976203, 58468465966688511615092908968878030091,
  76544469992122120881985438472068414731, 67730911824933887830878321569258028299,
  18404493440827895537805611893864807691, 24079968603327974513735685383041596683,
  37621876340046517470651707908728306955, 32444788976352188022506911526904413451,
  72831045115681228564620217776136011019, 82690361246159862004672118089612541195,
  33303954199841387744397573900080790795, 6357612442773603294201570200415386891,
  35943074242862490142035417025904917771, 2084573123221214984337551562742709515,
  60056405466768804527543596223054757131, 22233263388825094887415272424486747403,
  45326420473031541340085863619943218443, 28044519334444108913195877190152502539,
  31587405373529639170592256332103433483, 15832061468220195873646004045406027019,
  30184175240245562676086108187655683339, 33489321734242042515383572774328483083,
  45879517698931648579852835946697866507, 19083873342995913585672780163051961611,
  4717810774412439798162025228471385355, 67566281140324566090013489160348253451,
  76170148282116113979523872734270995723, 27104302365774412637415112450240953611,
  21299368986908285162582281912410717451, 6687140235667881199859360116790279435,
  3150780426813590551421613171565673739, 37816501365714050359851905601562492171,
  78082763503651638619105904634664336651, 447540874838895917317923520165461259,
  73222773644063039958801360070514326795, 81198141618772535196224202432196394251] : List ℕ).getD i 0

private def Checked (i : ℕ) : Prop :=
  let r := i+7
  let e := exponent i
  2^64<e ∧ e+2*r-1<Period ∧ (fast 128 (e+2*r-1) M+D r)%M=0

private instance (i : ℕ) : Decidable (Checked i) := by unfold Checked; infer_instance
private theorem checked (i : Fin 36) : Checked i.val := by fin_cases i <;> decide +kernel

theorem no_anchor (k r : ℕ) (hk : k<2^64) (low : 7≤r) (high : r≤42) :
    ¬2^128 ∣ 3^(k+2*r-1)+D r := by
  let i : Fin 36 := ⟨r-7,by omega⟩
  have data := checked i
  unfold Checked at data
  dsimp only at data
  rw [show i.val+7=r by dsimp [i]; omega] at data
  obtain ⟨large,small,cert⟩ := data
  exact distinguish (k+2*r-1) (exponent i.val+2*r-1) (D r) (by omega) small cert

theorem finite_bound (k r j u B : ℕ) (hk : 252≤k) (upper : k<2^64) (hr : 7≤r)
    (bo : B%2=1) (depth : 3^k+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3) :
    2*(3*r+j)<k := by
  have sh : 2^(3*r)∣3^k+5 := ⟨u,depth⟩
  have maxr : r≤42 := by
    by_contra! bad
    exact minus_five k upper (dvd_trans (pow_dvd_pow 2 (show 128≤3*r by omega)) sh)
  obtain ⟨b,_,_,id⟩ := valuation_identity k r j u B hr bo depth exitEq
  have bound : 3*r+j<128 := by
    by_contra! tooLong
    exact no_anchor k r upper hr maxr (dvd_trans (pow_dvd_pow 2 tooLong) ⟨b,id⟩)
  have cutoff : 255≤k := by
    by_contra! small
    have d : 16∣3^k+5 := dvd_trans (pow_dvd_pow 2 (show 4≤3*r by omega)) sh
    have no : ¬16∣3^k+5 := by interval_cases k <;> decide
    exact no d
  omega

end CollatzNumericalResidues
