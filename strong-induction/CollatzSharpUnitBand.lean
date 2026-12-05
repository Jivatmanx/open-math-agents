import CollatzAllUnitWords
import CollatzUnitObstruction

/-! The positive and negative cofactor thresholds coincide on an infinite
progression, for the same interval of fixed ambient heights. -/
namespace CollatzSharpUnitBand
open CollatzMersenneHeight CollatzUnitObstruction
set_option autoImplicit false

theorem exact_threshold (t q B : ℕ) (lower : 1297*member t≤B) (upper : B≤1600*member t) :
    Route q B (member t) ↔ 36*member t+31<q := by
  constructor
  · intro route
    by_contra! fee
    exact no_route t q B upper fee route
  · intro fee
    have p : 0<member t := by dsimp only [member,base]; omega
    have b : base%3=1 := by decide +kernel
    have m : modulus%3=0 := by decide +kernel
    have tag : member t%3=1 := by simp [member,Nat.add_mod,Nat.mul_mod,b,m]
    exact CollatzUnitWordTable.unit_route _ _ _ p (by omega) fee lower

end CollatzSharpUnitBand
