import CollatzZeroExtraSources
import CollatzZeroSwitchWords

/-! An additional cutoff source on an even exact-depth-four subsequence. -/
namespace CollatzZeroSwitch
open CollatzStrongInduction CollatzZero CollatzZeroRows CollatzZeroExtraSources CollatzExactDepth
set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem lift21 (n v : ℕ) (eq : 43046721*n=91+16777216*v) :
    landing 21 ((1594323*n-17)/8)=v ∧ landing 24 (n-10)=v := by
  have inv : (5748929*43046721)%16777216=1 := by
    rw [show 5748929*43046721=16777216*14750513+1 by norm_num]
  have residue : (5748929*91)%16777216=3058843 := by norm_num
  have tag := residue_of_product _ _ _ _ _ 5748929 3058843 eq inv residue
  let w := n/16777216
  have nr : n=3058843+16777216*w := by dsimp [w]; rw [←tag,Nat.mod_add_div]
  have vr : v=7848332+43046721*w := by
    have a : 91+16777216*v=91+16777216*(7848332+43046721*w) := by
      calc _=43046721*n := eq.symm
           _=_ := by rw [nr]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<(16777216:ℕ)) (Nat.add_left_cancel a)
  have z (s : ℕ) : (1594323*(3058843+16777216*s)-17)/8=609597968534+2^21*(1594323*s) := by
    rw [show 1594323*(3058843+16777216*s)=(609597968534+2^21*(1594323*s))*8+17 by ring,
        Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0<(8:ℕ))]
  have b (s : ℕ) : 3058843+16777216*s-10=3058833+2^24*s := by
    rw [show 3058843+16777216*s=(3058833+2^24*s)+10 by ring,Nat.add_sub_cancel]
  have tr : landing 21 609597968534=7848332 ∧ oddCount 21 609597968534=3 := target_word
  have sr : landing 24 3058833=7848332 ∧ oddCount 24 3058833=16 := source_word
  rw [nr,z,b,landing_cylinder,landing_cylinder,tr.1,tr.2,sr.1,sr.2,vr]
  constructor <;> ring

private theorem cheap (u q : ℕ) (p : 8≤u) (h : 3*q+1=131072*u) :
    0<3*u-10 ∧ 128*(3*u-10)<q := by omega

theorem switched (j hh v q : ℕ) (big : 20≤j) (shape : hh+4=3*j)
    (qeq : 3*q+1=2^hh) (form : 27*9^j=91+16777216*v) :
    landing 21 (Z j)=v ∧ landing (hh+7) (3*2^(hh-17)-10)=v ∧
    0<3*2^(hh-17)-10 ∧ 128*(3*2^(hh-17)-10)<q := by
  let n := (3:ℕ)^(2*j-13)
  have rep : 9^j=1594323*n := by
    change (3^2)^j=3^13*3^(2*j-13)
    rw [←pow_mul,←pow_add,show 13+(2*j-13)=2*j by omega]
  have eq : 43046721*n=91+16777216*v := by
    calc _=27*(1594323*n) := by ring
         _=_ := by rw [←rep]; exact form
  obtain ⟨zz,tt⟩ := lift21 n v eq
  clear eq form
  have b : 2^(hh-17)=8^(j-7) := by rw [show hh-17=3*(j-7) by omega,pow_mul]; rfl
  have sz := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) (show 1≤j-7 by omega)
  have block := ten_blocks (j-7) 3 (by decide) (by omega)
  have np : 9^(j-7)*3=n := by
    dsimp [n]; rw [show 2*j-13=2*(j-7)+1 by omega,pow_succ,pow_mul]; rfl
  have scale : 2^hh=131072*2^(hh-17) := by
    conv_lhs => rw [show hh=17+(hh-17) by omega,pow_add]
    rfl
  refine ⟨?_,?_,cheap _ _ (b.symm ▸ sz) (qeq.trans scale)⟩
  · rw [ordinaryZ,rep]; exact zz
  · rw [b,show 3*8^(j-7)=8^(j-7)*3 by ring,show hh+7=3*(j-7)+24 by omega,
        (clocks _ _ _).1,block,np,tt]

end CollatzZeroSwitch
