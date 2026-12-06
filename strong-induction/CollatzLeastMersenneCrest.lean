import CollatzCrestInduction
import CollatzCrestCompanion

/-! Location of a minimum-rank failure if a Mersenne cofactor is the
numerically least failure. -/
namespace CollatzLeastMersenneCrest
open CollatzStrongInduction CollatzCrest CollatzHighCrest CollatzCrestDescent
open CollatzCrestCompanion CollatzPostRise
set_option autoImplicit false

private theorem lower (r k : ℕ) (le : k≤height r) : 3^k*(3*r+1)≤2^k*rho r := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le le
  rw [(parts r).2,rho,eq,pow_add,pow_add]
  have h := Nat.mul_le_mul_left (3^k*2^k*core r) (Nat.pow_le_pow_left (by decide : 2≤3) j)
  nlinarith only [h]

theorem localization (H : ℕ) (large : 3≤H) (prior : CollatzTriplingCertificate.Prior (Q H))
    (fails : ¬Phi (Q H)) : ∃ r, Eligible r ∧ ¬Phi r ∧ Below (rho r) ∧
    Q H < r ∧ r < 2*Q H ∧ rho r≤9*Q H ∧ height r≤2 ∧
    (height r=2 → r≤companion (Q H)) := by
  obtain ⟨fit,el,res,form,phase⟩ := family_data H large
  obtain ⟨_,_,rank,small,equiv,_⟩ := mersenne H large
  have ce := (comparison (Q H) _ 1 el res (by omega) (by decide) form phase).1
  obtain ⟨r,eligible,wrong,order,_⟩ := CollatzCrestInduction.minimum_failure ⟨Q H,el,fails⟩
  have cap : rho r≤9*Q H := by
    by_contra! bad
    exact fails (equiv.mp (order _ ce (by omega)))
  have rq : Q H≤r := by
    by_contra! less
    exact wrong (prior r less eligible)
  have hrank := rank_order (Q H) _ 1 el fit (by decide) form
  rw [image,if_pos phase] at hrank
  have above := hrank.2.2.2.2.2.1.trans hrank.2.2.2.2.2.2
  have strict : Q H < r := by
    by_contra! le
    have eq : r=Q H := by omega
    subst r; omega
  have co := Nat.odd_iff.mp (parts r).1
  have val := (parts r).2
  have rt : r%6=1 := eligible
  have one : 1≤height r := by
    by_contra! z
    rw [show height r=0 by omega,pow_zero,one_mul] at val; omega
  have near := lower r 1 one
  norm_num at near
  have short : height r≤2 := by
    by_contra! big
    have impossible := lower r 3 big
    norm_num at impossible; omega
  refine ⟨r,eligible,wrong,order,strict,by omega,cap,short,?_⟩
  intro two
  have v := lower r 2 two.ge
  norm_num at v
  dsimp [companion]; omega

end CollatzLeastMersenneCrest
