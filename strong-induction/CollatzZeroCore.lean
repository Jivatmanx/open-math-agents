import CollatzOneOddIndex

/-! Exact prefixes of X_m-2 on the prescribed Mersenne family. -/
namespace CollatzZero
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 3500000

def h (H : ℕ) := 2+2*3^H
def m (H : ℕ) := (h H+4)/3
def pole (H : ℕ) := if H%2=0 then 73 else 41
def A (j : ℕ) := 9^(j+1)
def Z (j : ℕ) := X j-2

theorem family (H : ℕ) (big : 3≤H) :
    20≤m H ∧ h H+4=3*m H ∧ 9^(m H)%128=(if H%2=0 then 65 else 33) := by
  let u := H-1
  have hu : H=u+1 := by dsimp [u]; omega
  have hm : m H=2+2*3^u := by
    dsimp [m,h]; rw [hu,pow_succ]; omega
  have p3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤u by omega)
  have he : h H+4=3*m H := by rw [hm,h,hu,pow_succ]; omega
  refine ⟨by rw [hm]; norm_num at p3; omega,he,?_⟩
  have three (i : ℕ) : 3^(2*i)%8=1 := by
    have v := (by decide : (3:ℕ)^2 ≡ 1 [MOD 8]).pow i
    simpa only [Nat.ModEq,←pow_mul,one_pow,show 1%8=1 by decide] using v
  have nine (i : ℕ) : 9^(16*i)%128=1 := by
    have v := (by decide : (9:ℕ)^16 ≡ 1 [MOD 128]).pow i
    simpa only [Nat.ModEq,←pow_mul,one_pow,show 1%128=1 by decide] using v
  by_cases ev : H%2=0
  · rw [if_pos ev]
    have e : u=2*(u/2)+1 := by omega
    have r : 3^u%8=3 := by
      conv_lhs => rw [e,pow_succ,Nat.mul_mod,three]
    have mm : m H=16*(m H/16)+8 := by omega
    conv_lhs => rw [mm,pow_add,Nat.mul_mod,nine]; norm_num
  · rw [if_neg ev]
    have e : u=2*(u/2) := by omega
    have r : 3^u%8=1 := by conv_lhs => rw [e,three]
    have mm : m H=16*(m H/16)+4 := by omega
    conv_lhs => rw [mm,pow_add,Nat.mul_mod,nine]; norm_num

theorem ordinaryZ (j : ℕ) : Z j=(9^j-17)/8 := by
  change (9^j-1)/8-2=(9^j-17)/8; omega

theorem halves (k u : ℕ) : landing k (2^k*u)=u := by
  induction k generalizing u with
  | zero => simp [landing]
  | succ k ih =>
    rw [show 2^(k+1)*u=2*(2^k*u) by rw [pow_succ]; ring,landing]
    simpa [shortcut] using ih u

private theorem start (H : ℕ) (big : 3≤H) :
    A (m H)%128=pole H ∧ landing 4 (Z (m H))=(A (m H)-pole H)/128 := by
  have v := (family H big).2.2
  rw [ordinaryZ,A,pow_succ]
  by_cases ev : H%2=0
  · rw [if_pos ev] at v
    have f : 9^(m H)=65+128*(9^(m H)/128) := by omega
    have form : (9^(m H)-17)/8=6+2^4*(9^(m H)/128) := by omega
    rw [pole,if_pos ev,form,landing_cylinder]
    have aa : landing 4 6=4 := by decide
    have bb : oddCount 4 6=2 := by decide
    rw [aa,bb]; omega
  · rw [if_neg ev] at v
    have f : 9^(m H)=33+128*(9^(m H)/128) := by omega
    have form : (9^(m H)-17)/8=2+2^4*(9^(m H)/128) := by omega
    rw [pole,if_neg ev,form,landing_cylinder]
    have aa : landing 4 2=2 := by decide
    have bb : oddCount 4 2=2 := by decide
    rw [aa,bb]; omega

theorem exact_prefix (H D W : ℕ) (big : 3≤H) (odd : W%2=1)
    (form : A (m H)=pole H+2^(D+3)*W) :
    4≤D ∧ landing D (Z (m H))=W := by
  obtain ⟨res,first⟩ := start H big
  have lo : 4≤D := by
    by_contra! bad
    have c : pole H=73 ∨ pole H=41 := by unfold pole; split <;> simp
    rcases c with c|c <;> rw [c] at res form <;> interval_cases D <;> norm_num at form <;> omega
  refine ⟨lo,?_⟩
  have fac : 2^(D+3)=128*2^(D-4) := by
    conv_lhs => rw [show D+3=7+(D-4) by omega,pow_add]
    rfl
  rw [fac,mul_assoc] at form
  have four : landing 4 (Z (m H))=2^(D-4)*W := by omega
  rw [show D=4+(D-4) by omega,(clocks 4 (D-4) _).1,four,halves]

theorem seven_block (a : ℕ) (pos : 0<a) : landing 3 (8*a-7)=9*a-7 := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem seven_blocks (r v : ℕ) (pos : 0<v) (fit : 7≤8^r*v) :
    landing (3*r) (8^r*v-7)=9^r*v-7 := by
  induction r generalizing v with
  | zero => simp [landing]
  | succ r ih =>
    have ap : 0<8^r*v := by positivity
    rw [show 3*(r+1)=3+3*r by omega,(clocks 3 (3*r) _).1,
      show 8^(r+1)*v=8*(8^r*v) by rw [pow_succ]; ring,seven_block _ ap,
      show 9*(8^r*v)=8^r*(9*v) by ring,ih (9*v) (by omega) (by nlinarith only [ap]),
      pow_succ]; ring_nf

theorem divisibility_at (j l D W a : ℕ) (form : A j=l+2^(D+3)*W) (fit : a≤D) :
    ∃ v, A j=l+2^(a+3)*v := by
  refine ⟨2^(D-a)*W,?_⟩
  rw [form,←Nat.mul_assoc,←pow_add,show a+3+(D-a)=D+3 by omega]

end CollatzZero
