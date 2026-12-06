import CollatzZeroCore

namespace CollatzZeroRows
open CollatzStrongInduction CollatzExactDepth CollatzZero
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem residue_of_product (f x M l v inv R : ℕ)
    (lin : f*x=l+M*v) (i : (inv*f)%M=1) (r : (inv*l)%M=R) : x%M=R := by
  have mod : f*x ≡ l [MOD M] := by
    change (f*x)%M=l%M
    rw [lin]; simp [Nat.add_mod]
  have scale := mod.mul_left inv
  change (inv*(f*x))%M=(inv*l)%M at scale
  rw [←Nat.mul_assoc,←Nat.mod_mul_mod,i,one_mul,r] at scale
  exact scale

theorem even9 (k hh v : ℕ) (large : 20≤k) (shape : hh+4=3*k)
    (depth : A k=73+4096*v) :
    landing 9 (Z k)=v ∧ landing (hh+7) (3*2^(hh-5)-5)=v := by
  let x := (9:ℕ)^(k-3)
  have xp : 9^k=729*x := by
    conv_lhs => rw [show k=3+(k-3) by omega,pow_add]
    rfl
  have ap : A k=6561*x := by rw [A,pow_succ,xp]; ring
  have lin : 6561*x=73+4096*v := ap.symm.trans depth
  have xr0 := residue_of_product _ _ _ _ _ 2657 1449 lin (by decide) (by decide)
  let u := x/4096
  have xr : x=1449+4096*u := by
    dsimp [u]; rw [←xr0,Nat.mod_add_div]
  have vr : v=2321+6561*u := by
    rw [xr] at lin; clear ap xp depth xr0 xr; omega
  have zs : Z k=132038+2^9*(729*u) := by
    rw [ordinaryZ,xp,xr]; clear ap xp lin depth xr0 xr vr; omega
  have bs : 3*x-5=4342+2^12*(3*u) := by
    rw [xr]; clear ap xp lin depth xr0 xr vr zs; omega
  have zl : landing 9 132038=2321 := by decide +kernel
  have zo : oddCount 9 132038=2 := by decide +kernel
  have bl : landing 12 4342=2321 := by decide +kernel
  have bo : oddCount 12 4342=7 := by decide +kernel
  have source : 3*2^(hh-5)-5=8^(k-3)*3-5 := by
    rw [show hh-5=3*(k-3) by omega,pow_mul]; ring_nf
  have vp : 0<(8:ℕ)^(k-3) := by positivity
  have kt : 1≤k-3 := by omega
  have room := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) kt
  have run := CollatzRiseRoutes.minus_five_blocks (k-3) 3 (by decide) (by omega)
  have be : 9^(k-3)*3-5=3*x-5 := by dsimp [x]; rw [Nat.mul_comm]
  constructor
  · rw [zs,landing_cylinder,zl,zo,vr]; ring
  · rw [source,show hh+7=3*(k-3)+12 by omega,(clocks _ _ _).1,run,be,bs,landing_cylinder,bl,bo]
    rw [vr]; ring

theorem even9_family (H D W : ℕ) (big : 3≤H) (tag : H%2=0) (fit : 9≤D)
    (form : A (m H)=pole H+2^(D+3)*W) :
    landing 9 (Z (m H))=(A (m H)-73)/2^(9+3) ∧
    landing (h H+7) (3*2^(h H-5)-5)=(A (m H)-73)/2^(9+3) := by
  rw [pole,if_pos tag] at form
  obtain ⟨v,eq⟩ := divisibility_at (m H) 73 D W 9 form fit
  have hh := family H big
  have land := even9 (m H) (h H) v hh.1 hh.2.1 eq
  have quotient : (A (m H)-73)/2^(9+3)=v := by rw [eq]; omega
  rwa [quotient]
theorem even17 (k hh v : ℕ) (large : 20≤k) (shape : hh+4=3*k)
    (depth : A k=73+1048576*v) :
    landing 17 (Z k)=v ∧ landing (hh+10) (2^(hh-10)-7)=v := by
  let x := (9:ℕ)^(k-5)
  have xp : 9^k=59049*x := by
    conv_lhs => rw [show k=5+(k-5) by omega,pow_add]
    rfl
  have ap : A k=531441*x := by rw [A,pow_succ,xp]; ring
  have lin : 531441*x=73+1048576*v := ap.symm.trans depth
  have xr0 := residue_of_product _ _ _ _ _ 95505 680409 lin (by decide) (by decide)
  let u := x/1048576
  have xr : x=680409+1048576*u := by
    dsimp [u]; rw [←xr0,Nat.mod_add_div]
  have vr : v=344846+531441*u := by
    rw [xr] at lin; clear ap xp depth xr0 xr; omega
  have zs : Z k=5022183878+2^17*(59049*u) := by
    rw [ordinaryZ,xp,xr]; clear ap xp lin depth xr0 xr vr; omega
  have bs : 2*x-7=1360811+2^21*(1*u) := by
    rw [xr]; clear ap xp lin depth xr0 xr vr zs; omega
  have zl : landing 17 5022183878=344846 := by decide +kernel
  have zo : oddCount 17 5022183878=2 := by decide +kernel
  have bl : landing 21 1360811=344846 := by decide +kernel
  have bo : oddCount 21 1360811=12 := by decide +kernel
  have source : 2^(hh-10)-7=8^(k-5)*2-7 := by
    have bp : 2^(hh-10)=2^(3*(k-5))*2 := by
      conv_lhs => rw [show hh-10=3*(k-5)+1 by omega,pow_add]
      rfl
    rw [bp,pow_mul]; rfl
  have vp : 0<(8:ℕ)^(k-5) := by positivity
  have kt : 1≤k-5 := by omega
  have room := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) kt
  have run := seven_blocks (k-5) 2 (by decide) (by omega)
  have be : 9^(k-5)*2-7=2*x-7 := by dsimp [x]; rw [Nat.mul_comm]
  constructor
  · rw [zs,landing_cylinder,zl,zo,vr]; ring
  · rw [source,show hh+10=3*(k-5)+21 by omega,(clocks _ _ _).1,run,be,bs,landing_cylinder,bl,bo]
    rw [vr]; ring

theorem even17_family (H D W : ℕ) (big : 3≤H) (tag : H%2=0) (fit : 17≤D)
    (form : A (m H)=pole H+2^(D+3)*W) :
    landing 17 (Z (m H))=(A (m H)-73)/2^(17+3) ∧
    landing (h H+10) (2^(h H-10)-7)=(A (m H)-73)/2^(17+3) := by
  rw [pole,if_pos tag] at form
  obtain ⟨v,eq⟩ := divisibility_at (m H) 73 D W 17 form fit
  have hh := family H big
  have land := even17 (m H) (h H) v hh.1 hh.2.1 eq
  have quotient : (A (m H)-73)/2^(17+3)=v := by rw [eq]; omega
  rwa [quotient]
theorem odd14 (k hh v : ℕ) (large : 20≤k) (shape : hh+4=3*k)
    (depth : A k=41+131072*v) :
    landing 14 (Z k)=v ∧ landing (hh+8) (2^(hh-9)-5)=v := by
  let x := (9:ℕ)^(k-5)
  have xp : 9^k=59049*x := by
    conv_lhs => rw [show k=5+(k-5) by omega,pow_add]
    rfl
  have ap : A k=531441*x := by rw [A,pow_succ,xp]; ring
  have lin : 531441*x=41+131072*v := ap.symm.trans depth
  have xr0 := residue_of_product _ _ _ _ _ 95505 114617 lin (by decide) (by decide)
  let u := x/131072
  have xr : x=114617+131072*u := by
    dsimp [u]; rw [←xr0,Nat.mod_add_div]
  have vr : v=464723+531441*u := by
    rw [xr] at lin; clear ap xp depth xr0 xr; omega
  have zs : Z k=846002402+2^14*(59049*u) := by
    rw [ordinaryZ,xp,xr]; clear ap xp lin depth xr0 xr vr; omega
  have bs : 4*x-5=458463+2^19*(1*u) := by
    rw [xr]; clear ap xp lin depth xr0 xr vr zs; omega
  have zl : landing 14 846002402=464723 := by decide +kernel
  have zo : oddCount 14 846002402=2 := by decide +kernel
  have bl : landing 19 458463=464723 := by decide +kernel
  have bo : oddCount 19 458463=12 := by decide +kernel
  have source : 2^(hh-9)-5=8^(k-5)*4-5 := by
    have bp : 2^(hh-9)=2^(3*(k-5))*4 := by
      conv_lhs => rw [show hh-9=3*(k-5)+2 by omega,pow_add]
      rfl
    rw [bp,pow_mul]; rfl
  have vp : 0<(8:ℕ)^(k-5) := by positivity
  have kt : 1≤k-5 := by omega
  have room := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) kt
  have run := CollatzRiseRoutes.minus_five_blocks (k-5) 4 (by decide) (by omega)
  have be : 9^(k-5)*4-5=4*x-5 := by dsimp [x]; rw [Nat.mul_comm]
  constructor
  · rw [zs,landing_cylinder,zl,zo,vr]; ring
  · rw [source,show hh+8=3*(k-5)+19 by omega,(clocks _ _ _).1,run,be,bs,landing_cylinder,bl,bo]
    rw [vr]; ring

theorem odd14_family (H D W : ℕ) (big : 3≤H) (tag : H%2≠0) (fit : 14≤D)
    (form : A (m H)=pole H+2^(D+3)*W) :
    landing 14 (Z (m H))=(A (m H)-41)/2^(14+3) ∧
    landing (h H+8) (2^(h H-9)-5)=(A (m H)-41)/2^(14+3) := by
  rw [pole,if_neg tag] at form
  obtain ⟨v,eq⟩ := divisibility_at (m H) 41 D W 14 form fit
  have hh := family H big
  have land := odd14 (m H) (h H) v hh.1 hh.2.1 eq
  have quotient : (A (m H)-41)/2^(14+3)=v := by rw [eq]; omega
  rwa [quotient]
end CollatzZeroRows
