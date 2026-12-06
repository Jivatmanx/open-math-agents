import CollatzZeroArms
import CollatzZeroBase

namespace CollatzZeroExtraSources
open CollatzStrongInduction CollatzZero CollatzZeroLicenses CollatzZeroArms CollatzCrest
open CollatzTriplingCertificate CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem low_numerical (v q : ℕ) (form : 3*q+1=440320+497664*v) (prior : Prior q) :
    Good (3435+3888*v) := by
  let a := 1018+1152*v
  let b := 1357+1536*v
  have ga : Good a := below_least prior (by dsimp [a]; omega) (by dsimp [a]; omega)
  have small : shortcut b=2*a := by
    dsimp [a,b]; rw [shortcut,if_neg (by omega)]; omega
  have gb := (shortcut_good b).mpr (small.symm ▸ (even_step a).mpr ga)
  have high := prior b (by dsimp [b]; omega) (by dsimp [b]; omega) gb
  have hit : landing 9 (3*b)=landing 4 (3435+3888*v) := by
    have t : 3*b=4071+2^9*(9*v) := by dsimp [b]; ring
    have s : 3435+3888*v=3435+2^4*(243*v) := by ring
    have x : landing 9 4071=5798 ∧ oddCount 9 4071=6 := by decide +kernel
    have y : landing 4 3435=5798 ∧ oddCount 4 3435=3 := by decide +kernel
    rw [t,s,landing_cylinder,landing_cylinder,x.1,x.2,y.1,y.2]; ring
  exact (same hit).mp high

theorem source128 (H : ℕ) (big : 4≤H) :
    let hh := h H
    let q := Q H
    (Prior q → Good (2^(hh-7)-5)) ∧ (Pay7 (8*q-1) → Good (2^(hh-7)-5)) := by
  intro hh q
  have fam := family H (by omega)
  have qf := (CollatzCrestCompanion.family_data H (by omega)).2.2.2.1
  change 3*q+1=2^hh*1 at qf
  rw [Nat.mul_one] at qf
  obtain ⟨factor,_,_,_⟩ := unit_spec H (by omega)
  change 2^(hh-2)=1+3^(H+1)*_ at factor
  let u := 2^(hh-11)
  have fit : 56≤hh := by dsimp [hh]; omega
  have P : 2^hh=2048*u := by simpa [u] using power_split hh 0 11 (by omega) (by omega)
  have s : 2^(hh-7)=16*u := power_split hh 7 11 (by omega) (by omega)
  have div5 : 3^(H+1)=243*3^(H+1-5) := by
    conv_lhs => rw [show H+1=5+(H+1-5) by omega,pow_add]
    rfl
  have hf : 2^hh=4*2^(hh-2) := by
    simpa using power_split hh 0 2 (by omega) (by omega)
  have mod : 2^hh%243=4 := by
    rw [hf,factor,div5]; simp [Nat.add_mod,Nat.mul_mod]
  have res : u%243=215 := by
    have eq : (2048*u)%243=4 := P ▸ mod
    have repr := Nat.mod_add_div (2048*u) 243
    rw [eq] at repr
    have lin : 2048*u=4+243*(2048*u/243) := repr.symm
    exact CollatzZeroRows.residue_of_product _ _ _ _ _ 236 215 lin (by decide) (by decide)
  let v := u/243
  have uv : u=215+243*v := by dsimp [v]; rw [←res,Nat.mod_add_div]
  have sform : 2^(hh-7)-5=3435+3888*v := by rw [s,uv]; omega
  have act : 3*q+1=440320+497664*v := by rw [qf,P,uv]; ring
  rw [sform]
  refine ⟨low_numerical v q act,?_⟩
  intro law; exact seven_small law _ (by omega) (by omega)

theorem lift43 (k hh : ℕ) (big : 20≤k) (sh : hh+4=3*k) :
    landing (3*(k-2)) (2^(hh-2)-7)=B k 6 7 := by
  have p : 2^(hh-2)=8^(k-2)*1 := by rw [show hh-2=3*(k-2) by omega,pow_mul]; simp
  have room := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) (show 1≤k-2 by omega)
  rw [p,seven_blocks _ _ (by decide) (by omega),Nat.mul_one,B,
      show 2*k+2-6=2*(k-2) by omega,pow_mul]; rfl

theorem lift77 (k hh : ℕ) (big : 20≤k) (sh : hh+4=3*k) :
    landing (3*(k-4)+1) (2^(hh-7)-5)=B k 9 7 := by
  have p : 2^(hh-7)=8^(k-4)*2 := by
    rw [show hh-7=3*(k-4)+1 by omega,pow_succ,pow_mul]; rfl
  have room := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) (show 1≤k-4 by omega)
  rw [p,(CollatzExactDepth.clocks _ _ _).1,
      CollatzRiseRoutes.minus_five_blocks _ _ (by decide) (by omega),B,
      show 2*k+2-9=2*(k-4)+1 by omega,pow_succ,pow_mul]
  change shortcut (9^(k-4)*2-5)=9^(k-4)*3-7
  have huge := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) (show 1≤k-4 by omega)
  rw [shortcut,if_neg (by omega)]; omega

theorem ten_blocks (r v : ℕ) (pos : 0<v) (fit : 10≤8^r*v) :
    landing (3*r) (8^r*v-10)=9^r*v-10 := by
  induction r generalizing v with
  | zero => simp [landing]
  | succ r ih =>
    have ap : 0<8^r*v := by positivity
    rw [show 8^(r+1)*v=8*(8^r*v) by rw [pow_succ]; ring] at fit
    have block : landing 3 (8*(8^r*v)-10)=9*(8^r*v)-10 := by
      simp only [landing,shortcut]; split_ifs <;> omega
    rw [show 3*(r+1)=3+3*r by omega,(CollatzExactDepth.clocks 3 (3*r) _).1,
        show 8^(r+1)*v=8*(8^r*v) by rw [pow_succ]; ring,block,
        show 9*(8^r*v)=8^r*(9*v) by ring,ih (9*v) (by omega) (by nlinarith only [fit,ap]),
        pow_succ]; ring_nf

theorem lift310 (k hh : ℕ) (big : 20≤k) (sh : hh+4=3*k) :
    landing (1+3*(k-2)) (2^(hh-1)-7)=B k 5 10 := by
  have p : 2^(hh-1)=8^(k-2)*2 := by
    rw [show hh-1=3*(k-2)+1 by omega,pow_succ,pow_mul]; rfl
  have room := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) (show 1≤k-2 by omega)
  rw [p,(CollatzExactDepth.clocks 1 _ _).1,show landing 1 (8^(k-2)*2-7)=8^(k-2)*3-10 by
    simp only [landing,shortcut]; split_ifs <;> omega,
    ten_blocks _ _ (by decide) (by omega),B,show 2*k+2-5=2*(k-2)+1 by omega,pow_succ,pow_mul]
  rfl

end CollatzZeroExtraSources
