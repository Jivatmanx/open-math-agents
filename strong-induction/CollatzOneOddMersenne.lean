import CollatzCrestCompanion

namespace CollatzOneOddMersenne
open CollatzStrongInduction CollatzExactDepth CollatzLatePowers CollatzPostRise
open CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem smaller_antecedent (s : ℕ) :
    landing (3*s+6) (6*2^(3*s+2)-7)=X (s+2)-2 := by
  have pos8 : 0<(8:ℕ)^s := by positivity
  have pos9 : 0<(9:ℕ)^s := by positivity
  have pow2 : (2:ℕ)^(3*s+2)=8^s*4 := by rw [pow_add,pow_mul]; rfl
  have head : landing 2 (6*2^(3*s+2)-7)=8^s*18-5 := by
    rw [pow2]; simp only [landing,shortcut]; split_ifs <;> omega
  have mid := CollatzRiseRoutes.minus_five_blocks s 18 (by decide) (by omega)
  have mod8 := (by decide : (9:ℕ) ≡ 1 [MOD 8]).pow s
  change 9^s%8=1^s%8 at mod8
  rw [one_pow] at mod8
  rw [show 3*s+6=2+(3*s+4) by omega,(clocks 2 (3*s+4) _).1,head,
      (clocks (3*s) 4 _).1,mid]
  change landing 4 (9^s*18-5)=(9^(s+2)-1)/8-2
  rw [pow_add]; norm_num
  simp only [landing,shortcut]; split_ifs <;> omega

theorem five_gate (i : ℕ) :
    landing 5 (32*i+18)=27*i+17 ∧ landing 5 (288*i+181)=27*i+17 := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem following (m : ℕ) : X (m+1)=9*X m+1 := by
  have md := (by decide : (9:ℕ) ≡ 1 [MOD 8]).pow m
  change 9^m%8=1^m%8 at md
  rw [one_pow] at md
  change (9^(m+1)-1)/8=9*((9^m-1)/8)+1
  rw [pow_succ]; omega

theorem one_mod_four (i : ℕ) :
    let m := 2+2*3^(4*i)
    landing 5 (X m-2)=landing 5 (X (m+1)) := by
  intro m
  have mod16 := (by decide : (3:ℕ)^4 ≡ 1 [MOD 16]).pow i
  change (3^4)^i%16=1^i%16 at mod16
  rw [←pow_mul,one_pow] at mod16
  have mm : m%32=4 := by dsimp [m]; omega
  have form : m=32*(m/32)+4 := by omega
  have mod256 := (by decide : (9:ℕ)^32 ≡ 1 [MOD 256]).pow (m/32)
  change (9^32)^(m/32)%256=1^(m/32)%256 at mod256
  rw [←pow_mul,one_pow] at mod256
  have eq : 9^m%256=161 := by
    conv_lhs => rw [form,pow_add,Nat.mul_mod,mod256]; norm_num
  have pos : 0<(9:ℕ)^m := by positivity
  have lift : 9^m=256*(9^m/256)+161 := by omega
  have rep : X m=32*(X m/32)+20 := by
    change (9^m-1)/8=32*(((9^m-1)/8)/32)+20
    generalize 9^m/256=v at lift
    rw [lift]
    omega
  obtain ⟨a,b⟩ := five_gate (X m/32)
  rw [following,show X m-2=32*(X m/32)+18 by omega,
      show 9*X m+1=288*(X m/32)+181 by omega]
  exact a.trans b.symm

end CollatzOneOddMersenne
