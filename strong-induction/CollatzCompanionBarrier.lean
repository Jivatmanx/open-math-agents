import CollatzHalfShadow
import CollatzCrestCompanion

/-! On the first rise of the adjacent Mersenne number, a visitor with
bounded excess odd count pays at least the companion cofactor and its rank. -/
namespace CollatzCompanionBarrier
open CollatzStrongInduction CollatzExactDepth CollatzCrest CollatzHalfShadow
open CollatzCrestCompanion CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 5000000

private theorem rise_value (d a : ℕ) (le : a≤d) :
    landing a (2^d-1)=3^a*2^(d-a)-1 := by
  simpa [CollatzRiseRoutes.U] using CollatzCrest.rise_prefix d a 1 le (by decide)

private theorem enough_clocks (d a b y : ℕ) (sz : 2≤d) (within : a≤d)
    (tag : y%3=0) (low : y+2<4*2^d)
    (hit : landing b y=landing a (2^d-1)) : a≤b := by
  by_contra! short
  let k := a-b
  let W := 3^k*2^(d-k)
  have kp : 1≤k := by dsimp [k]; omega
  have part : d-k=b+(d-a) := by dsimp [k]; omega
  have three : 3^a=3^b*3^k := by rw [←pow_add,show b+k=a by dsimp [k]; omega]
  have two : 2^(d-k)=2^b*2^(d-a) := by rw [←pow_add,←part]
  have val := hit.trans (rise_value d a within)
  have vp : 0<3^a*2^(d-a) := by positivity
  have finish : 2^b*(landing b y+1)=3^b*W := by
    rw [show landing b y+1=3^a*2^(d-a) by omega,three]; dsimp [W]; rw [two]; ring
  have p3 : 3^k=3*3^(k-1) := by
    conv_lhs => rw [show k=1+(k-1) by omega,pow_add]
    rfl
  have p2 : 2^k=2*2^(k-1) := by
    conv_lhs => rw [show k=1+(k-1) by omega,pow_add]
    rfl
  have div : W%3=0 := by dsimp [W]; rw [p3]; simp [Nat.mul_mod]
  have comp := Nat.pow_le_pow_left (by decide : 2≤3) (k-1)
  have slope : 3*2^k≤2*3^k := by rw [p2,p3]; omega
  have split : 2^d=2^k*2^(d-k) := by rw [←pow_add,show k+(d-k)=d by dsimp [k]; omega]
  have ample : 3*2^d≤2*W := by
    have r := Nat.mul_le_mul_right (2^(d-k)) slope
    rw [split]; dsimp [W]; nlinarith only [r]
  let E := b-oddCount b y
  obtain ⟨l,h,_⟩ := tail b y W finish
  change y+1≤3^E*W at l
  change 3^E*W≤y+2^E at h
  by_cases z : E=0
  · rw [z] at l h; norm_num at l h; omega
  · have tw := Nat.pow_le_pow_left (by decide : 2≤3) E
    have tr := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤E by omega)
    have dsize := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) sz
    have wpos : 1≤W := by norm_num at dsize; omega
    have comp2 := Nat.mul_le_mul_right (W-1) tr
    have bas : 3^E*W=3^E*(W-1)+3^E := by nth_rw 1 [show W=W-1+1 by omega]; ring
    norm_num at comp2 dsize
    omega

private theorem root_at (j : ℕ) :
    landing (5+2*j) 3=1 ∧ oddCount (5+2*j) 3=2+j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨l,o⟩ := clocks (5+2*j) 2 3
    rw [ih.1] at l o
    rw [ih.2] at o
    rw [show 5+2*(j+1)=(5+2*j)+2 by omega]
    change landing ((5+2*j)+2) 3=1 at l
    change oddCount ((5+2*j)+2) 3=2+j+1 at o
    exact ⟨l,by omega⟩

private theorem viable (d E : ℕ) (lo : 2*3^E≤landing d 3+2^E)
    (hi : landing d 3+1≤2*3^E) (strict : 0<E → landing d 3+1<2*3^E) :
    2≤d ∧ 8*3^(oddCount d 3)≤3*(2^d*3^E) := by
  by_cases early : d<5
  · have size : landing d 3≤8 := by interval_cases d <;> decide
    have p3 := Nat.pow_le_pow_left (by decide : 2≤3) E
    have eb : E≤1 := by
      by_contra! bad
      have z := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤E by omega)
      norm_num at z; omega
    interval_cases d <;> interval_cases E <;> norm_num [landing,oddCount,shortcut] at *
  · let j := (d-5)/2
    have h := root_at j
    rcases (show d=5+2*j ∨ d=(5+2*j)+1 by dsimp [j]; omega) with eq|eq
    · rw [eq,h.1] at lo hi strict
      have p3 := Nat.pow_le_pow_left (by decide : 2≤3) E
      have ez : E=0 := by
        by_contra! bad
        have z := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤E by omega)
        norm_num at z; omega
      refine ⟨by omega,?_⟩
      rw [eq,h.2,ez,pow_zero,Nat.mul_one,pow_add 2 5,pow_mul,pow_add 3 2]
      have z := Nat.pow_le_pow_left (by decide : 3≤4) j
      norm_num at *; omega
    · have v := (clocks (5+2*j) 1 3).1
      rw [h.1] at v
      change landing ((5+2*j)+1) 3=2 at v
      rw [eq,v] at lo hi
      have p3 := Nat.pow_le_pow_left (by decide : 2≤3) E
      by_cases ez : E=0
      · rw [ez] at hi; norm_num at hi
      · have z := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤E by omega)
        norm_num at z; omega

private theorem floor_rank (c k : ℕ) (fit : k≤height c) : 3^k*(3*c+1)≤2^k*rho c := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le fit
  rw [(parts c).2,rho,eq,pow_add,pow_add]
  have le := Nat.mul_le_mul_left (3^k*2^k*core c) (Nat.pow_le_pow_left (by decide : 2≤3) j)
  nlinarith only [le]

theorem half_threshold (H d q c a b : ℕ) (sd : 2≤d) (qf : 3*q+1=2*2^d)
    (ternary : 3^(H+1)∣2^d-2) (el : Eligible c) (within : a≤d)
    (hit : landing b (3*c)=landing a (2^d-1)) (few : oddCount b (3*c)≤a+H) :
    4*q-1≤3*c ∧ 9*q≤rho c := by
  have ct : c%6=1 := el
  have F := (parts c).2
  have co := Nat.odd_iff.mp (parts c).1
  by_cases large : 2*q≤c
  · have h1 : 1≤height c := by
      by_contra! bad
      rw [show height c=0 by omega,pow_zero,one_mul] at F; omega
    have lb := floor_rank c 1 h1
    norm_num at lb; omega
  have ycap : 3*c+2<4*2^d := by omega
  have later := enough_clocks d a b (3*c) sd within (by omega) ycap hit
  let t := b-a
  have bt : b=t+a := by dsimp [t]; omega
  have pos : 0<3^a*2^(d-a) := by positivity
  have form := hit.trans (rise_value d a within)
  have bin : 2^d=2^a*2^(d-a) := by rw [←pow_add,show a+(d-a)=d by omega]
  have landingEq : 2^a*(landing (t+a) (3*c)+1)=3^a*2^d := by
    rw [←bt,show landing b (3*c)+1=3^a*2^(d-a) by omega,bin]; ring
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) sd
  have ev : 2^d=2*2^(d-1) := by
    conv_lhs => rw [show d=1+(d-1) by omega,pow_add]
    rfl
  obtain ⟨w,V,E,wp,tag,rep,scale,ratio,lo,hi,strict⟩ :=
    projection H (2^d) (3*c) t a (by norm_num at big; omega) ternary (by omega)
      (by omega) landingEq (by rwa [←bt])
  have w3 : w=3 := by
    by_contra! bad
    have prod := Nat.mul_le_mul_right (2^d) (show 10≤w+1 by omega)
    omega
  subst w
  obtain ⟨time,ratio2⟩ := viable t E lo hi strict
  have ex := Nat.mul_le_mul_right (2^d-2) ratio2
  have pay : 8*(2^d-2)≤3*(2^t*V) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(3:ℕ)^(oddCount t 3) by positivity)
    calc
      3^(oddCount t 3)*(8*(2^d-2))=(8*3^(oddCount t 3))*(2^d-2) := by ring
      _ ≤ (3*(2^t*3^E))*(2^d-2) := ex
      _ = 3^(oddCount t 3)*(3*(2^t*V)) := by
        rw [show (3*(2^t*3^E))*(2^d-2)=(3*2^t)*(3^E*(2^d-2)) by ring,←scale]; ring
  have pow4 : 2^t=4*2^(t-2) := by
    conv_lhs => rw [show t=2+(t-2) by omega,pow_add]
    rfl
  have rep4 : 3*c=3+4*(2^(t-2)*V) := by rw [rep,pow4]; ring
  have h2 : 2≤height c := by
    by_contra! bad
    rcases (show height c=0 ∨ height c=1 by omega) with z|z <;> rw [z] at F <;> norm_num at F <;> omega
  have rank := floor_rank c 2 h2
  norm_num at rank big
  omega

theorem mersenne_half (H c a b : ℕ) (large : 3≤H) (el : Eligible c)
    (within : a≤E H-1) (hit : landing b (3*c)=landing a (mers (E H-1)))
    (few : oddCount b (3*c)≤a+H) :
    companion (Q H)≤c ∧ 9*Q H≤rho c := by
  obtain ⟨fit,_,_,form,_⟩ := family_data H large
  have bin : 2^(E H)=2*2^(E H-1) := by
    conv_lhs => rw [show E H=1+(E H-1) by omega,pow_add]
    rfl
  have half : 2^(E H-1)=2*2^(E H-2) := by
    conv_lhs => rw [show E H-1=1+(E H-2) by omega,pow_add]
    rfl
  have base := (unit_spec H (by omega)).1
  have ter : 3^(H+1)∣2^(E H-1)-2 := by
    refine ⟨2*CollatzPostRise.U H,?_⟩
    rw [half,base,show 2*(1+3^(H+1)*CollatzPostRise.U H)=2+3^(H+1)*(2*CollatzPostRise.U H) by ring]
    omega
  obtain ⟨fee,rank⟩ := half_threshold H (E H-1) (Q H) c a b (by omega)
    (by omega) ter el within hit few
  exact ⟨by dsimp [companion]; omega,rank⟩

end CollatzCompanionBarrier
