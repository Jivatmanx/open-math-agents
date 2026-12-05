import CollatzRiseRoutes

/-! A shifted Mersenne sequence closes both unit holes using only smaller
tripling cofactors and ordinary comparisons inside the original rise height. -/
namespace CollatzRiseExceptions
open CollatzStrongInduction CollatzMersenneHeight CollatzRiseRoutes
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

theorem exception_route (e q n : ℕ) (qform : 3*q+1=2^e)
    (fee : 32*(n+1)≤q) (binary : n%16=15) (ternary : n%9=7)
    (earlier : ∀ s, 0<s → s<n → s%3≠0 → Route q (3^e-1) s) : Route q (3^e-1) n := by
  obtain ⟨a,u,odd,decomp⟩ := Nat.exists_eq_two_pow_mul_odd (n:=(n+1)/16) (by omega)
  let k := a+3
  let w := 2^k*u
  let M (i : ℕ) := U (k+i) u
  have up : 0<u := by have := Nat.odd_iff.mp odd; omega
  have kpos : 3≤k := by dsimp only [k]; omega
  have wn : 2*w=n+1 := by
    have z : 16*((n+1)/16)=n+1 := by omega
    rw [decomp] at z
    dsimp only [w,k]; rw [pow_add]; norm_num <;> nlinarith only [z]
  have wshape (i : ℕ) : M i=2^i*w-1 := by
    dsimp only [M,U,w]; rw [pow_add,show 2^k*2^i*u=2^i*(2^k*u) by ring]
  have nrep : M 1=n := by rw [wshape]; norm_num; omega
  have positive : 0<2^k := by positivity
  have tiny : u≤w := by
    have := Nat.mul_le_mul_right u (show 1≤2^k by omega)
    dsimp only [w]; omega
  have u_unit : u%3≠0 := by
    intro bad
    have wmod : w%3=0 := by simp [w,Nat.mul_mod,bad]
    omega
  have ru := earlier u up (by omega) u_unit
  have allsmall (i : ℕ) (hi : i≤6) : M i<q := by
    have le := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hi)
    rw [wshape]; norm_num at le; omega
  have bitlength : k+8≤e := by
    have small : 2^(k+7)<2^e := by
      have z := Nat.mul_le_mul_left (2^k) up
      rw [pow_add]; norm_num
      dsimp only [w] at wn; omega
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e≤k+7 by omega)
    omega
  have box (x : ℕ) (low : x<2^e) : x≤3^e-1 := early_stays e 0 x low (by omega) 0 (le_refl _)
  have pair (i : ℕ) (le : i≤5) (phase : (3^(k+i)*u)%4=3) :
      Route q (3^e-1) (M i) ↔ Route q (3^e-1) (M (i+1)) := by
    have v := adjacent (k+i) u up phase
    have f := allsmall i (by omega)
    have g := allsmall (i+1) (by omega)
    have link := meeting q e (M i) (M (i+1)) ((k+i)+2) (((k+i)+1)+2)
      (by omega) (by omega) (by omega) (by omega) (by simpa only [M,Nat.add_assoc] using v)
    exact link
  have descend (i : ℕ) (le : i≤5) (tag : M (i+1)%6=1) (known : Route q (3^e-1) (M (i+1))) :
      Route q (3^e-1) (M i) := by
    have f := allsmall (i+1) (by omega)
    have g := allsmall i (by omega)
    have child := Route.triple known f tag (box _ (by omega))
    have eq := switched (k+i) u (by omega) up
    exact (meeting q e (3*M (i+1)) (M i) 3 2 (by omega) (by omega)
      (by omega) (by omega) (by simpa only [M,Nat.add_assoc] using eq)).mp child
  rw [←nrep]
  by_cases first : (3^k*u)%4=3
  · have form : M 0=w-1 := by simpa using wshape 0
    have val : shortcut (M 0)=(3*w-2)/2 := by
      rw [form,shortcut,if_neg (by omega)]; omega
    have src := earlier (shortcut (M 0)) (by omega) (by omega) (by omega)
    have f := allsmall 0 (by omega)
    exact (pair 0 (by omega) (by simpa using first)).mp (Route.backward src (box _ (by omega)))
  · have odd3 : (3^k*u)%2=1 := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=k)).mul odd)
    have residue : (3^k*u)%4=1 := by omega
    have phase (i : ℕ) (hi : 3^i%4=3) : (3^(k+i)*u)%4=3 := by
      rw [pow_add,show 3^k*3^i*u=(3^k*u)*3^i by ring,Nat.mul_mod,residue,hi]
    have r6 : M 6=64*w-1 := by simpa using wshape 6
    have r5 : M 5=32*w-1 := by simpa using wshape 5
    have r3 : M 3=8*w-1 := by simpa using wshape 3
    let c := M 6/3
    have facts : 3*c=M 6 ∧ c%6=1 := by dsimp only [c]; omega
    have f := allsmall 6 (by omega)
    have next : shortcut c=2^(k+5)*u := by
      rw [shortcut,if_neg (by omega),pow_add,show 2^k*2^5*u=32*w by dsimp only [w]; ring]; omega
    have core := CollatzCrossingBox.double_path q (3^e-1) (k+5) u ru
      (by rw [show 2^(k+5)*u=32*w by dsimp only [w]; rw [pow_add]; ring]; exact box _ (by omega))
    have rc : Route q (3^e-1) c := Route.backward (next.symm ▸ core) (box _ (by omega))
    have top := Route.triple rc (show c<q by omega) facts.2 (box _ (by omega))
    rw [facts.1] at top
    have five := (pair 5 (by decide) (phase 5 (by decide))).mpr top
    have four := descend 4 (by decide) (by change M 5%6=1; omega) five
    have three := (pair 3 (by decide) (phase 3 (by decide))).mpr four
    have two := descend 2 (by decide) (by change M 3%6=1; omega) three
    exact (pair 1 (by decide) (phase 1 (by decide))).mpr two

end CollatzRiseExceptions
