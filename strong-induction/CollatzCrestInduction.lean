import CollatzCrestDescent

namespace CollatzCrestInduction
open CollatzStrongInduction CollatzCrest CollatzCrestDescent
set_option autoImplicit false

theorem low_suffices (base : ∀ q, Eligible q → height q≤19 → Phi q) :
    ∀ q, Eligible q → Phi q := by
  have go (r : ℕ) : ∀ q, rho q=r → Eligible q → Phi q := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro q eq el
      by_contra failure
      have prior : Below (rho q) := by
        intro c tag lt
        exact ih (rho c) (by omega) c rfl tag
      exact failure (base q el (refined_least_failure q el failure prior))
  exact fun q el => go (rho q) q rfl el

theorem collatz_iff_low : (∀ n, 0<n → Good n) ↔
    (∀ q, Eligible q → height q≤19 → Phi q) := by
  constructor
  · exact fun all q tag _ => CollatzTriplingCertificate.all_iff_tripling.mp all q tag
  · exact fun below => CollatzTriplingCertificate.all_iff_tripling.mpr (low_suffices below)

theorem minimum_failure (some : ∃ q, Eligible q ∧ ¬Phi q) :
    ∃ q, Eligible q ∧ ¬Phi q ∧ Below (rho q) ∧ height q≤19 := by
  classical
  let P (r : ℕ) := ∃ c, rho c=r ∧ Eligible c ∧ ¬Phi c
  obtain ⟨Q,el,bad⟩ := some
  have existsR : ∃ r, P r := ⟨rho Q,Q,rfl,el,bad⟩
  obtain ⟨q,eq,tag,fail⟩ := Nat.find_spec existsR
  have prior : Below (rho q) := by
    intro c ct lt
    by_contra wrong
    exact Nat.find_min existsR (eq ▸ lt) ⟨c,rfl,ct,wrong⟩
  exact ⟨q,tag,fail,prior,refined_least_failure q tag fail prior⟩

end CollatzCrestInduction
