import CollatzFinalMod
import CollatzFinalRows

namespace CollatzFinalFirst
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzFinalSigned CollatzFinalLift
open CollatzFinalRows CollatzFinalMod CollatzPostRise CollatzTriplingCertificate CollatzCrest
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem depth_le (a r y w : ℕ) (odd : w%2=1) (eq : 2^r*w=2^a*y) : a≤r := by
  by_contra! bad
  have p : 2^a=2^r*(2*2^(a-r-1)) := by
    conv_lhs => rw [show a=r+(1+(a-r-1)) by omega,pow_add,pow_add 2 1]
    rfl
  rw [p,Nat.mul_assoc] at eq
  have v := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^r) eq
  rw [Nat.mul_assoc] at v; omega

private theorem fit (x c a r w R : ℕ) (odd : w%2=1) (form : x+c=2^r*w)
    (mod : x%2^a=R) (add : R+c=2^a) : a≤r := by
  have rep := Nat.mod_add_div x (2^a)
  rw [mod] at rep
  apply depth_le a r (1+x/2^a) w odd
  calc _=x+c := form.symm
       _=(R+c)+2^a*(x/2^a) := by omega
       _=_ := by rw [add];ring

def Result (H c E a r w : ℕ) :=
  let k := K H
  let u := 3^(r-E-1)*w
  a≤r ∧ (landing r (X (k-8))=u-1 ∧ landing r (X k)=3*u-1 ∧ landing r (X (k-9))=9*u-1) ∧
  (BalancedAt k 8 (r+2) ∨ BalancedAt k 9 (r+2)) ∧
  (∀ d t, 0<d → d<k → t<r+2 → ¬BalancedAt k d t) ∧
  (Prior (Q H) → Good (3*Q H) ∧ Phi (8*Q H-1))

private theorem result (H c E a r w : ℕ) (big : 3≤H) (lo : 19≤E) (hi : E≤36)
    (room : E+1≤a) (af : a≤r) (odd : w%2=1) (form : X (K H)+c=2^r*w)
    (cert : Checked c E a) : Result H c E a r w := by
  have size := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) big
  have large : 9<K H := by dsimp [K];norm_num at size;omega
  obtain ⟨arms,meet,first⟩ := first_clock (K H) c E a r w (by omega) lo hi room af odd form cert
  refine ⟨af,arms,meet,first,?_⟩
  intro prior
  have gx : Good (X (K H)) := by
    rcases meet with a|b
    · exact source_good H 8 _ big (by decide) (by omega) a prior
    · exact source_good H 9 _ big (by decide) large b prior
  exact ⟨(q_target H big).mpr gx,fun _ => (license_target H big).mpr gx⟩

theorem first_row (H r w : ℕ) (big : 3≤H) (tag : H%2^40=236031769657) (odd : w%2=1)
    (form : X (K H)+6787109676=2^r*w) : Result H 6787109676 35 42 r w := by
  let R := 2^42-6787109676
  have mod := residue 39 236031769657 H R tag (by decide +kernel) (by decide +kernel)
  have af := fit _ _ 42 _ _ R odd form mod (by decide +kernel)
  exact result _ _ _ _ _ _ big (by decide) (by decide) (by decide) af odd form row1

theorem second_row (H r w : ℕ) (big : 3≤H) (tag : H%2^43=6005022886504) (odd : w%2=1)
    (form : X (K H)+6033972566=2^r*w) : Result H 6033972566 36 45 r w := by
  let R := 2^45-6033972566
  have mod := residue 42 6005022886504 H R tag (by decide +kernel) (by decide +kernel)
  have af := fit _ _ 45 _ _ R odd form mod (by decide +kernel)
  exact result _ _ _ _ _ _ big (by decide) (by decide) (by decide) af odd form row2

#print axioms first_row
#print axioms second_row
end CollatzFinalFirst
