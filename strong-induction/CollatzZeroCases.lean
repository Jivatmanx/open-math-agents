import CollatzZeroBankUse
import CollatzZeroCasesGeneric

namespace CollatzZeroStrata
open CollatzStrongInduction CollatzZero

theorem covered (H D W : ℕ) (big : 89≤H) (odd : W%2=1) (form : A (m H)=pole H+2^(D+3)*W)
    (which : Covered H D) (law : PriorAt H) : Good (Z (m H)) :=
  covered_from_bank H D W big odd form which law (bank H big law)

end CollatzZeroStrata
