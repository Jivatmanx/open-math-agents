import CollatzFirstCrossing

/-! For positive H the target cannot start above the earlier score maximum.
Only the terminal score of the immediately preceding normalized path is used. -/
namespace CollatzInitialLevel
open CollatzStrongInduction CollatzExactDepth CollatzBalancedDeadline
open CollatzNormalizedCatalogue CollatzFirstCrossing CollatzRunVisitors

set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem first_digit (j : ℕ) : X j%8=j%8 := by
  have residue (n : ℕ) : 9^n ≡ 1+8*n [MOD 64] := by
    induction n with
    | zero => decide
    | succ n ih =>
      have z := ih.mul_right 9
      rw [pow_succ]
      apply z.trans
      rw [show (1+8*n)*9=1+8*(n+1)+64*n by ring]
      simp [Nat.ModEq]
  have z := residue j
  change 9^j%64=(1+8*j)%64 at z
  rw [←native_form j] at z
  omega

private theorem bits3 (H : ℕ) : 3^H%8=1 ∨ 3^H%8=3 := by
  induction H with
  | zero => decide
  | succ h ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with a|a <;> rw [a] <;> decide

private theorem bits7 (h : ℕ) : 2^h%7=1 ∨ 2^h%7=2 ∨ 2^h%7=4 := by
  induction h with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with a|a|a <;> rw [a] <;> decide

private theorem previous (H : ℕ) (pos : 1≤H) :
    let j := 3^H
    let x := X j
    91≤x ∧ (x%8=1 ∨ x%8=3) ∧ x%7=0 ∧ X (j+1)=9*x+1 := by
  intro j x
  have jj : 3≤j := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) pos
  have big := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) jj
  have form := native_form j
  change 8*x+1=9^j at form
  have div : j=3*3^(H-1) := by
    dsimp only [j]
    conv_lhs => rw [show H=(H-1)+1 by omega,pow_succ]
    ring
  have unit := (by decide : 9^3 ≡ 1 [MOD 7]).pow (3^(H-1))
  have md : 9^j%7=1 := by
    rw [div,pow_mul]
    change ((9^3)^(3^(H-1)))%7=1%7
    simpa only [Nat.ModEq,one_pow] using unit
  have next := native_form (j+1)
  rw [pow_succ,←form] at next
  have d : x%8=j%8 := first_digit _
  have allowed : j%8=1 ∨ j%8=3 := bits3 H
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem two_odds (x : ℕ) (bits : x%8=1 ∨ x%8=3) (div : x%7=0) :
    ∃ d z k : ℕ, landing d x=z ∧ oddCount d x=2 ∧
      2^d*z=9*x+k ∧ k≤7 ∧ ∀ h : ℕ, z≠2^h := by
  rcases bits with a|a
  · let w := x/8
    have eq : x=8*w+1 := by dsimp only [w]; omega
    refine ⟨3,9*w+2,7,?_,?_,by omega,by decide,?_⟩
    · rw [eq]; simp only [landing,shortcut]; split_ifs <;> omega
    · rw [eq]; simp only [oddCount,shortcut]; split_ifs <;> omega
    · intro h bad
      have m := bits7 h
      omega
  · let w := x/8
    have eq : x=8*w+3 := by dsimp only [w]; omega
    refine ⟨2,18*w+8,5,?_,?_,by omega,by decide,?_⟩
    · rw [eq]; simp only [landing,shortcut]; split_ifs <;> omega
    · rw [eq]; simp only [oddCount,shortcut]; split_ifs <;> omega
    · intro h bad
      have m := bits7 h
      omega

theorem third_odd (H : ℕ) (pos : 1≤H) :
    let j := 3^H
    let x := X j
    ∃ n, oddCount n x=3 ∧ 2^n*landing n x<4*X (j+1) := by
  intro j x
  obtain ⟨big,bits,div,next⟩ := previous H pos
  change 91≤x at big
  change X (j+1)=9*x+1 at next
  obtain ⟨d,z,k,hit,count,scaled,small,nonpow⟩ := two_odds x bits div
  have zp : 0<z := hit ▸ CollatzLateBase.land_pos d (by omega : 0<x)
  obtain ⟨h,w,wo,shape⟩ := Nat.exists_eq_two_pow_mul_odd (n:=z) zp.ne'
  have mod := Nat.odd_iff.mp wo
  have wg : 3≤w := by
    by_contra! low
    have norm : w=1 := by omega
    rw [norm,Nat.mul_one] at shape
    exact nonpow h shape
  obtain ⟨e,co⟩ := halves h w
  rw [←shape] at e co
  obtain ⟨z1,o1⟩ := clocks d h x
  rw [hit,e] at z1
  rw [hit,co,count] at o1
  refine ⟨d+h+1,?_,?_⟩
  · rw [(clocks (d+h) 1 x).2,z1,o1]
    change 2+0+(w%2+0)=3
    omega
  · rw [(clocks (d+h) 1 x).1,z1,pow_succ 2 (d+h),pow_add 2 d h]
    change 2^d*2^h*2*shortcut w<4*X (j+1)
    have step : 2*shortcut w=3*w+1 := by rw [shortcut,if_neg (by omega)]; omega
    have product := congrArg (fun a : ℕ => 2^d*2^h*a) step
    have limit := Nat.mul_le_mul_left (2^d*2^h) wg
    rw [shape] at scaled
    rw [next]; nlinarith only [product,limit,scaled,small,big]

/-- If the preceding certified trajectory has terminal score <= C then its
successor X_K cannot already cross C at clock zero. -/
theorem zero_excluded (H C u : ℕ) (pos : 1≤H) :
    let j := 3^H
    landing u (X j)=1 → score (4*j) (X j) u≤(C:ℤ) →
    ¬Cross (4*(j+1)) C 0 (X (j+1)) := by
  intro j hit cap cross
  obtain ⟨n,count,above⟩ := third_odd H pos
  change oddCount n (X j)=3 at count
  change 2^n*landing n (X j)<4*X (j+1) at above
  have b := (previous H pos).1
  change 91≤X j at b
  have yp := CollatzLateBase.land_pos n (by omega : 0<X j)
  have shr := Nat.mul_le_mul_left (2^n) (Nat.log2_self_le yp.ne')
  rw [←pow_add] at shr
  have hi := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=X (j+1))) (by decide : 0<4)
  have combined : 2^(n+(landing n (X j)).log2)<(2:ℕ)^(2+((X (j+1)).log2+1)) := by
    rw [pow_add 2 2]; exact lt_trans (lt_of_le_of_lt shr above) hi
  have bits : n+(landing n (X j)).log2≤2+(X (j+1)).log2 := by
    by_contra! bad
    have flip := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show 2+((X (j+1)).log2+1)≤n+(landing n (X j)).log2 by omega)
    omega
  change C+0+(X (j+1)).log2<4*(j+1)+2*0 at cross
  have prev : Cross (4*j) C n (X j) := by unfold Cross; rw [count]; omega
  exact (not_lt_of_ge cap) (cross_excludes _ _ _ _ _ prev hit)

end CollatzInitialLevel
