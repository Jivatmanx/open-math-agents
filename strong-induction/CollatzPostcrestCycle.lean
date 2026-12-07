import CollatzFinalMod

/-! Algebraic checks for the two actual post-crest arms, sorted first-hit
    losses, and the point of entry into the translated negative cycle. -/
namespace CollatzPostcrestCycle
open CollatzStrongInduction CollatzExactDepth CollatzFinalSigned CollatzFinalMod
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1500

theorem lift_arms (z : ℕ) :
    landing 7 ((243*(795+1024*z)-1)/8)=566+729*z ∧
    landing 10 (795+1024*z-5)=566+729*z ∧
    1024*(566+729*z)=729*(795+1024*z)+29 := by
  have low : 795+1024*z-5=790+2^10*z := by omega
  have high : (243*(795+1024*z)-1)/8=24148+2^7*(243*z) := by omega
  have data : landing 7 24148=566 ∧ oddCount 7 24148=1 ∧
      landing 10 790=566 ∧ oddCount 10 790=6 := by decide +kernel
  rw [low,high,landing_cylinder,landing_cylinder,data.1,data.2.1,data.2.2.1,data.2.2.2]
  exact ⟨by ring,rfl,by ring⟩

private theorem exponent_shape (A : ℕ) (tag : A%128=35) :
    ∃ z, 3^(2*A+2-5)=795+1024*z := by
  let m := 2*A+2-5
  have d := Nat.mod_add_div A 128
  rw [tag] at d
  have e : m=67+256*(A/128) := by dsimp [m];omega
  have md := (by decide +kernel : (3:ℕ)^256 ≡ 1 [MOD 1024]).pow (A/128)
  have res : 3^m%1024=795 := by
    rw [e,pow_add,pow_mul]
    have z := md.mul_left (3^67)
    change (3^67*(3^256)^(A/128))%1024=(3^67*1^(A/128))%1024 at z
    rw [one_pow,Nat.mul_one] at z
    exact z.trans (by decide +kernel)
  exact ⟨3^m/1024,by simpa only [res] using (Nat.mod_add_div (3^m) 1024).symm⟩

theorem common (A : ℕ) (tag : A%128=35) :
    let h := 2*A+2
    landing 7 ((3^h-1)/8)=landing 10 (3^(h-5)-5) ∧
    1024*landing 7 ((3^h-1)/8)=3^(h+1)+29 := by
  intro h
  have bound := Nat.mod_le A 128
  rw [tag] at bound
  have he : h=h-5+5 := by dsimp [h];omega
  obtain ⟨z,hz⟩ := exponent_shape A tag
  change 3^(h-5)=795+1024*z at hz
  have base : (3:ℕ)^h=243*(795+1024*z) := by
    calc (3:ℕ)^h=3^(h-5+5) := congrArg (fun n : ℕ => 3^n) he
         _=_ := by rw [pow_add,hz];ring
  obtain ⟨l,r,v⟩ := lift_arms z
  rw [pow_succ 3 h,base,hz,l,r]
  exact ⟨rfl,by omega⟩

theorem actual :
    let h := 2*3^610809+2
    landing 7 ((3^h-1)/8)=landing 10 (3^(h-5)-5) ∧
    1024*landing 7 ((3^h-1)/8)=3^(h+1)+29 := by
  have eq := mpow_correct 3 20 610809 128 (by decide)
  have small : mpow 3 20 610809 128=35 := by decide +kernel
  rw [small] at eq
  exact common _ eq

def separated : ℕ → List ℕ → Prop
  | _, [] => True
  | i, v::tail => i+1≤v ∧ separated (i+1) tail

def loss (v : ℕ) : ℚ := (3*(v:ℚ)-1)/(3*v)
def product : List ℕ → ℚ
  | [] => 1
  | v::xs => loss v * product xs

theorem sorted_loss (xs : List ℕ) (i : ℕ) (positive : 0 < i) (h : separated i xs) :
    (i:ℚ) ≤ product xs * ((i:ℚ)+xs.length) := by
  induction xs generalizing i with
  | nil => simp [product]
  | cons v xs ih =>
    obtain ⟨big,tail⟩ := h
    have vi : (i:ℚ)+1 ≤ v := by exact_mod_cast big
    have ip : (0:ℚ) < i := by exact_mod_cast positive
    have den : 0 < 3*(v:ℚ) := by linarith
    have nonneg : 0 ≤ loss v := by unfold loss; apply div_nonneg _ den.le;linarith
    have one : (i:ℚ) ≤ loss v*(i+1) := by
      unfold loss
      rw [div_mul_eq_mul_div,le_div_iff₀ den]
      nlinarith
    have other : (i:ℚ)+1 ≤ product xs*((i:ℚ)+1+xs.length) := by
      simpa only [Nat.cast_add,Nat.cast_one] using ih (i+1) (by omega) tail
    calc
      (i:ℚ) ≤ loss v*(product xs*((i:ℚ)+1+xs.length)) :=
        one.trans (mul_le_mul_of_nonneg_left other nonneg)
      _ = product (v::xs)*((i:ℚ)+(v::xs).length) := by
        simp only [product,List.length_cons,Nat.cast_succ]
        ring

theorem periods :
    CollatzForcedTransfer.magnitudeEnd 3 5=5 ∧ CollatzForcedTransfer.magnitudeCount 3 5=2 ∧
    CollatzForcedTransfer.magnitudeEnd 11 17=17 ∧ CollatzForcedTransfer.magnitudeCount 11 17=7 ∧
    CollatzForcedTransfer.magnitudeEnd 11 55=55 ∧ CollatzForcedTransfer.magnitudeCount 11 55=7 := by decide

theorem first_hit_lift (x w g p r n : ℕ) (fit : p+2*n≤g)
    (shape : (x:ℤ)= -(w:ℤ)+2^(r+3*n)*3^(g-(p+2*n)))
    (hit : atS 1 r (-(w:ℤ))= -5) (counted : count 1 r (-(w:ℤ))=p) :
    (landing r x:ℤ)=2^(3*n)*3^(g-2*n)-5 := by
  have form : (1:ℤ)*(x:ℤ)= -(w:ℤ)+2^r*(2^(3*n)*3^(g-(p+2*n))) := by
    rw [one_mul,shape,pow_add];ring
  have atCut := (CollatzFinalSigned.lift 1 (-(w:ℤ)) r x _ (by decide) form).1
  rw [one_mul,hit,counted] at atCut
  have powers : (3:ℤ)^(g-2*n)=3^p*3^(g-(p+2*n)) := by
    rw [←pow_add,show p+(g-(p+2*n))=g-2*n by omega]
  rw [atCut,powers];ring

theorem translated_chain (n j : ℕ) (hn : 0<n) :
    let w := 3*8^n*9^j-5
    landing (3*n) w=3^(2*n+2*j+1)-5 ∧ oddCount (3*n) w=2*n := by
  intro w
  have large := Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) hn
  have jp : 0<(9:ℕ)^j := by positivity
  have enough : 5≤3*8^n*9^j := by
    norm_num at large
    nlinarith only [Nat.mul_le_mul large (show 1≤(9:ℕ)^j by omega)]
  have shape : w+5=2^(3*n)*(3*9^j) := by
    dsimp [w];rw [Nat.sub_add_cancel enough,pow_mul];ring
  obtain ⟨val,cnt⟩ := high_prefix n w (3*9^j) shape
  have same : (3:ℕ)^(2*n+2*j+1)=9^n*(3*9^j) := by rw [pow_succ,pow_add,pow_mul,pow_mul];ring
  exact ⟨by rw [same];omega,cnt⟩

#print axioms actual
#print axioms sorted_loss
#print axioms periods
#print axioms first_hit_lift
#print axioms translated_chain
end CollatzPostcrestCycle
