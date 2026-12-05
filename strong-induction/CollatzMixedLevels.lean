import CollatzFirstCrossing

/-! Integer-score blocks on either side of a positive-clock crossing. -/
namespace CollatzMixedLevels
open CollatzStrongInduction CollatzExactDepth CollatzRunVisitors CollatzBalancedDeadline
open CollatzElapsedCutoff CollatzFirstCrossing CollatzNormalizedCatalogue

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem waiting (A C t n x J : ℕ) (pos : 0<x)
    (start : landing t x<2^J) (grade : A+2*oddCount t x=C+t+J)
    (off : ¬Cross A (C+1) (t+n) x) (above : ∀ i<n, 7≤landing i (landing t x)) :
    oddCount n (landing t x)≤2 := by
  let y := landing t x
  let z := landing n y
  let o := oddCount n y
  obtain ⟨v,p⟩ := clocks t n x
  change landing (t+n) x=z at v
  change oddCount (t+n) x=oddCount t x+o at p
  dsimp only [Cross] at off
  rw [v,p] at off
  have zp : 0<z := CollatzLateBase.land_pos n (CollatzLateBase.land_pos t pos)
  have small := Nat.log2_self_le zp.ne'
  have cg := cubic_growth n y above
  have comp : 2^(3*(n+z.log2))<(2:ℕ)^(5*o+3*J) := calc
    _ = 2^(3*n)*(2^z.log2)^3 := by rw [Nat.mul_add,pow_add,←pow_mul,Nat.mul_comm z.log2 3]
    _ ≤ 2^(3*n)*z^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3)
    _ ≤ 2^(5*o)*y^3 := cg
    _ < 2^(5*o)*(2^J)^3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left start (by decide)) (by positivity)
    _ = _ := by rw [←pow_mul,Nat.mul_comm J 3,pow_add]
  have ex : 3*(n+z.log2)<5*o+3*J := by
    by_contra! h; exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)) comp
  change o≤2
  omega

theorem blocks (A C t n x : ℕ) (pos : 0<x) (first0 : ¬Cross A C t x)
    (first : Cross A C (t+1) x) (last0 : ¬Cross A (C+1) (t+1+n) x)
    (last : Cross A (C+1) (t+1+n+1) x)
    (above : ∀ i<n, 7≤landing i (landing (t+1) x)) :
    let y := landing (t+1) x
    let o := oddCount (n+1) y
    let v := n+1-o
    let J := A+2*oddCount (t+1) x-(C+(t+1))
    let J' := A+2*oddCount (t+1+n+1) x-((C+1)+(t+1+n+1))
    (o=2 ∨ o=3) ∧ J'+v+1=J+o := by
  intro y o v J J'
  obtain ⟨_,_,_,_,band,hi,gr⟩ := crossing_step A C t x pos first0 first
  obtain ⟨od,_,_,_,_,top,gr'⟩ := crossing_step A (C+1) (t+1+n) x pos last0 last
  change 3*2^J<4*y at band
  change y<2^J at hi
  change A+2*oddCount (t+1) x=C+(t+1)+J at gr
  change A+2*oddCount (t+1+n+1) x=(C+1)+(t+1+n+1)+J' at gr'
  have cnt := waiting A C (t+1) n x J pos hi gr last0 above
  obtain ⟨before,_⟩ := clocks (t+1) n x
  rw [before] at od
  change (landing n y)%2=1 at od
  have endcnt := (clocks n 1 y).2
  change o=oddCount n y+((landing n y)%2+0) at endcnt
  rw [od] at endcnt
  change oddCount n y≤2 at cnt
  obtain ⟨endpt,join⟩ := clocks (t+1) (n+1) x
  change landing (t+1+n+1) x=landing (n+1) y at endpt
  change oddCount (t+1+n+1) x=oddCount (t+1) x+o at join
  rw [endpt] at top
  change landing (n+1) y<2^J' at top
  have eq : 1+(n+1)+J'=J+2*o := by omega
  have aff := CollatzPowers.affine (n+1) y
  change 2^(n+1)*landing (n+1) y=3^o*y+_ at aff
  have lead : 3^o*y≤2^(n+1)*landing (n+1) y := by omega
  have upper : 2*(3^o*y)<2^J*4^o := calc
    _ ≤ 2*(2^(n+1)*landing (n+1) y) := Nat.mul_le_mul_left 2 lead
    _ < 2*(2^(n+1)*2^J') := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left top (by positivity)) (by decide)
    _ = 2^(1+(n+1)+J') := by rw [pow_add 2 (1+(n+1)),pow_add 2 1]; ring
    _ = _ := by rw [eq,pow_add 2 J,pow_mul]; rfl
  have ol : 2≤o := by
    by_contra! h
    rcases (show o=0 ∨ o=1 by omega) with a|a <;> rw [a] at upper <;> norm_num at upper <;> omega
  have total : o≤n+1 := odds_le _ _
  exact ⟨by omega,by dsimp only [v]; omega⟩

/-- From a crossing below 3R a cutoff entry or the next score level occurs
within five additional shortcuts. Iterating this need not lower the band. -/
theorem five_steps (A C t x R : ℕ) (pos : 0<x) (hr : 7≤R)
    (before : ¬Cross A C t x) (after : Cross A C (t+1) x)
    (small : landing (t+1) x<3*R) :
    (∃ i≤5, landing i (landing (t+1) x)<R) ∨ Cross A (C+1) (t+1+5) x := by
  by_contra! miss
  let y := landing (t+1) x
  let J := A+2*oddCount (t+1) x-(C+(t+1))
  obtain ⟨_,_,_,_,_,hi,gr⟩ := crossing_step A C t x pos before after
  have above : ∀ i<5, 7≤landing i y := fun i fit => hr.trans (miss.1 i fit.le)
  have cap := waiting A C (t+1) 5 x J pos hi gr miss.2 above
  change oddCount 5 y≤2 at cap
  have cg := cubic_growth 5 y above
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 5*oddCount 5 y≤10 by omega)
  have lo := Nat.pow_le_pow_left (miss.1 5 (le_refl _)) 3
  change R^3≤(landing 5 y)^3 at lo
  change y<3*R at small
  have top := Nat.pow_lt_pow_left small (by decide : 3≠0)
  rw [mul_pow] at top
  have endp := Nat.mul_le_mul_right (y^3) pow
  norm_num at cg endp top
  omega

theorem actual_rising_block :
    let x := X 28
    ¬Cross 112 32 47 x ∧ Cross 112 32 48 x ∧
      ¬Cross 112 33 51 x ∧ Cross 112 33 52 x ∧
      landing 48 x=1111624350344283131 ∧ landing 52 x=1875866091205977785 ∧
      oddCount 4 (landing 48 x)=3 := by
  dsimp only
  unfold Cross
  decide +kernel

end CollatzMixedLevels
