import CollatzOneOddClaims
import CollatzOneOddTable

/-! The 963 constructive leaves supply the universal cover. -/
namespace CollatzOneOddDescent
open CollatzStrongInduction CollatzCrest CollatzOneOddWords
set_option autoImplicit false

abbrev Psi := CollatzOneOddClaims.Psi

theorem bounded (N n : ℕ) (pos : 0<n) (le : n≤N)
    (prior : ∀ b, b≤128*N → b%12=7 → Phi b) : Good n :=
  CollatzOneOddClaims.bounded CollatzOneOddTable.c1_2 N n pos le prior

theorem all_iff : (∀ n, 0<n → Good n) ↔ ∀ t, Psi t :=
  CollatzOneOddClaims.all_iff CollatzOneOddTable.c1_2

theorem least_failure (q : ℕ) (eligible : Eligible q) (bad : ¬Phi q)
    (prior : ∀ b, Eligible b → rho b<rho q → Phi b) : height q≤15 :=
  CollatzOneOddClaims.least_failure CollatzOneOddTable.c1_2 q eligible bad prior

#print axioms bounded
#print axioms all_iff
#print axioms least_failure
end CollatzOneOddDescent
