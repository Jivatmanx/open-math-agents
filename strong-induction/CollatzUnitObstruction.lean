import UnitRayVerified
import CollatzUnitCutSound

/-! An affine component cut for a unit strictly below a Mersenne cofactor.
The band example is an arithmetic candidate, with no claim that it occurs
on the prescribed normalized Mersenne trajectory. -/
namespace CollatzUnitObstruction
open UnitRay UnitRayCertificate CollatzUnitCut CollatzMersenneHeight CollatzStrongInduction
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000

def base : ℕ := 151620168495089658047234047
def modulus : ℕ := 106939956310749872542710767812608
def member (t : ℕ) := base+modulus*t

theorem no_route (t q B : ℕ) (cap : B≤1600*member t) (fee : q≤36*member t+31) :
    ¬Route q B (member t) := by
  apply excludes_target certified target_mem (t:=t) _ cap fee
  change 1<151620168495089658047234047+106939956310749872542710767812608*t; omega

theorem no_descent (t q B s : ℕ) (low : s<member t) (cap : B≤1600*member t)
    (fee : q≤36*member t+31) : ¬From s q B (member t) :=
  excludes_smaller certified target_mem low cap fee

theorem upper_band (q P Y : ℕ) (eq : 2*Y=3*P+1)
    (size : 25*modulus+8≤P) (fee : q+36*modulus≤36*P+31) :
    ∃ n, 0<n ∧ n≤P ∧ n%3=1 ∧ ¬Route q (1024*Y) n := by
  let t := (P-base)/modulus
  have positive : 0<modulus := by decide
  have fb : base<modulus := by decide +kernel
  have rem := Nat.mod_lt (P-base) positive
  have part := Nat.mod_add_div (P-base) modulus
  have range : member t≤P ∧ P<member t+modulus := by
    dsimp only [member,t]; omega
  have p : 0<member t := by dsimp only [member,base]; omega
  have tag : member t%3=1 := by
    have b : base%3=1 := by decide +kernel
    have m : modulus%3=0 := by decide +kernel
    simp [member,Nat.add_mod,Nat.mul_mod,b,m]
  exact ⟨member t,p,range.1,tag,no_route t q _ (by omega) (by omega)⟩

def q4 : ℕ := (2^164-1)/3
def r4 : ℕ := (q4+127)/128
def t4 : ℕ := (4*r4-3-base)/modulus
def p4 : ℕ := member t4
def y4 : ℕ := (3*p4+1)/2

theorem h4_band :
    3*2^156+2≤y4 ∧ y4≤6*r4-4 ∧ p4≤4*r4-3 ∧ 32*p4+53≤q4 ∧
    p4%1296=511 ∧ y4%1088391168=657850367 ∧
    Good y4 ∧ ¬Route q4 (1024*y4) y4 := by
  have shape : 3*2^156+2≤y4 ∧ y4≤6*r4-4 ∧ p4≤4*r4-3 ∧ 32*p4+53≤q4 ∧
      p4%1296=511 ∧ y4%1088391168=657850367 := by decide +kernel
  have hit : landing 881 y4=1 := by decide +kernel
  refine ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1,shape.2.2.2.2.1,shape.2.2.2.2.2,
    (landing_good 881 _).mpr (hit.symm ▸ good_one),?_⟩
  have step : shortcut p4=y4 := by decide +kernel
  intro route
  exact no_route t4 q4 _ (by decide +kernel) (by decide +kernel)
    (Route.backward (step.symm ▸ route) (by decide +kernel : p4≤1024*y4))

end CollatzUnitObstruction
