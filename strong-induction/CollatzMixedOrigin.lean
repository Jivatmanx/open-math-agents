import CollatzCatalogueHeight

/-! The positive integer offset 5 treats a long repetition of OOE at a
genuine crossing. The dyadic shift is measured from the actual X_K. -/
namespace CollatzMixedOrigin
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzCrossingLog CollatzFirstCrossing

set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem mixed_log (K c s w R : ℕ) (pk : 0<K) (pw : 0<w) (pr : 0<R)
    (sh : landing c (X K)+5=2^s*w) (above : ∀ i≤c, R≤landing i (X K)) :
    let e := 2*K
    let Y := landing c (X K)
    let p := oddCount c (X K)
    let Λ := form e c s w p
    Λ=Real.log (1-1/(3:ℝ)^e)+Real.log (1+5/(Y:ℝ))+err c (X K) ∧
      0<Λ ∧ Λ≤(5+(p:ℝ)/3)/R := by
  intro e Y p Λ
  have yr : (R:ℝ)≤Y := by exact_mod_cast above c (le_refl _)
  have rp : (0:ℝ)<R := by exact_mod_cast pr
  have yp : (0:ℝ)<Y := lt_of_lt_of_le rp yr
  have wr : (0:ℝ)<w := by exact_mod_cast pw
  have ux : 0<Y+1 := by omega
  have shape : landing c (X K)+1=2^0*(Y+1) := by simp [Y]
  have orig := origin_log K c 0 (Y+1) pk ux shape
  obtain ⟨positive,ub⟩ := origin_size K c 0 (Y+1) R pk ux pr shape above
  change form e c 0 (Y+1) p=_ at orig
  change 0<form e c 0 (Y+1) p at positive
  change form e c 0 (Y+1) p≤(1+(p:ℝ)/3)/R at ub
  have sr : (2:ℝ)^s*w=(Y:ℝ)+5 := by exact_mod_cast sh.symm
  have logs := congrArg Real.log sr
  rw [Real.log_mul (by positivity) wr.ne',Real.log_pow] at logs
  have adjust (n : ℝ) (hn : 0<n) : Real.log (Y+n)=Real.log Y+Real.log (1+n/(Y:ℝ)) := by
    have id : (Y:ℝ)+n=Y*(1+n/(Y:ℝ)) := by field_simp
    rw [id,Real.log_mul yp.ne' (by positivity)]
  have changeform : Λ = form e c 0 (Y+1) p+Real.log ((Y:ℝ)+5)-Real.log ((Y:ℝ)+1) := by
    dsimp only [Λ,form]
    push_cast
    linarith only [logs]
  have up := Real.log_lt_log (show 0<(Y:ℝ)+1 by positivity) (show (Y:ℝ)+1<Y+5 by linarith)
  have delta : Real.log ((Y:ℝ)+5)-Real.log ((Y:ℝ)+1)≤4/(R:ℝ) := by
    have split : (Y:ℝ)+5=(Y+1)*(1+4/((Y:ℝ)+1)) := by field_simp; ring
    have a := Real.log_le_sub_one_of_pos (x:=1+4/((Y:ℝ)+1)) (by positivity)
    have b := one_div_le_one_div_of_le rp (show (R:ℝ)≤Y+1 by linarith)
    have four : 4/((Y:ℝ)+1)≤4/(R:ℝ) := by
      simpa only [one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤4)
    rw [split,Real.log_mul (by positivity) (by positivity)]
    linarith only [a,four]
  refine ⟨?_,by linarith only [positive,changeform,up],?_⟩
  · change Λ=Real.log (1-1/(3:ℝ)^e)+Real.log (1+5/(Y:ℝ))+err c (X K)
    rw [changeform,orig,adjust 5 (by norm_num),adjust 1 (by norm_num)]; ring
  · have combine : (5+(p:ℝ)/3)/R=(1+(p:ℝ)/3)/R+4/R := by ring
    rw [combine]; linarith only [ub,changeform,delta]

end CollatzMixedOrigin
