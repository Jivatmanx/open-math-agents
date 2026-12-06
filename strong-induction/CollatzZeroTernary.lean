import CollatzZeroBase

namespace CollatzZeroNeighbours
open CollatzStrongInduction CollatzCrest CollatzZero CollatzZeroLicenses CollatzRiseRoutes
set_option autoImplicit false
set_option maxHeartbeats 2800000

/-- J=2^(h-2)-1. This sources 9^(m-2)-7 at both boundary comparisons. -/
theorem minus_six (a q : ℕ) (tag : a%16=15) (bound : 3*q=4*(6561*a)+3)
    (cut : Small q) (prior : Pay7 q) : Good (6561*a-6) := by
  let c := (729*a-1)/2
  let b := 2187*a-2
  have pos : 0<a := by omega
  have src : Good (64*a-1) := cut _ (by omega) (by omega)
  have rise := (CollatzMersenneShadow.climb 6 a pos).1
  change landing 6 (64*a-1)=729*a-1 at rise
  have cell : 729*a-1=2*c := by dsimp [c]; omega
  have gr := (landing_good 6 _).mp src
  rw [rise,cell] at gr
  have gc : Good c := (even_step c).mp gr
  have ct : c%12=7 := by dsimp [c]; omega
  have bt : b%12=7 := by dsimp [b]; omega
  have lhs : Good (3*c) := prior c (by dsimp [c]; omega) ct gc
  have hit : landing 3 (3*c)=landing 4 b := by
    let v := a/16
    have av : a=15+16*v := by dsimp [v]; omega
    have x : 3*c=16401+2^3*(2187*v) := by dsimp [c]; rw [av]; omega
    have y : b=32803+2^4*(2187*v) := by dsimp [b]; rw [av]; omega
    have l : landing 3 16401=18452 ∧ oddCount 3 16401=2 := by decide +kernel
    have r : landing 4 32803=18452 ∧ oddCount 4 32803=2 := by decide +kernel
    rw [x,y,landing_cylinder,landing_cylinder,l.1,l.2,r.1,r.2]
  have gb : Good b := (same hit).mp lhs
  have top := prior b (by dsimp [b]; omega) bt gb
  rwa [show 3*b=6561*a-6 by dsimp [b]; omega] at top

/-- A 45-block ordinary inverse at the ternary anchor -5. -/
theorem minus_five (u q : ℕ) (pos : 0<u) (size : 3*q=4*(9^45*u)+3)
    (cut : Small q) : Good (2*(9^45*u)-5) := by
  have hit := CollatzRiseRoutes.minus_five_blocks 45 (2*u) (by omega) (by norm_num; omega)
  have base : Good (8^45*(2*u)-5) := by
    apply cut <;> norm_num at size ⊢ <;> omega
  have g := (landing_good (3*45) _).mp base
  rw [hit,show 9^45*(2*u)=2*(9^45*u) by ring] at g
  exact g

end CollatzZeroNeighbours
