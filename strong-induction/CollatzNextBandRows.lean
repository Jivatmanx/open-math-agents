import CollatzBand.Part00
import CollatzBand.Part01
import CollatzBand.Part02
import CollatzBand.Part03
import CollatzBand.Part04
import CollatzBand.Part05
import CollatzBand.Part06
import CollatzBand.Part07
import CollatzBand.Part08
import CollatzBand.Part09
import CollatzBand.Part10
import CollatzBand.Part11
import CollatzBand.Part12
import CollatzBand.Part13
import CollatzBand.Part14
import CollatzBand.Part15

/-! Complementary progressions and the union of the supplementary routes. -/
namespace CollatzNextBandRows
open CollatzCutoff64 CollatzNextBand CollatzMersenneHeight
set_option autoImplicit false
set_option maxRecDepth 100000

def gaps : List (ℕ × ℕ) := [(725594112,297262079),
  (483729408,115863551),
  (483729408,357728255),
  (483729408,478660607),
  (1088391168,113654783),
  (1088391168,657850367),
  (12397455648,747919775),
  (12397455648,4880404991),
  (12397455648,2584579871),
  (12397455648,10849550303),
  (12397455648,10917574751),
  (2448880128,254742527),
  (2448880128,1479182591),
  (483729408,198174719),
  (483729408,359417855),
  (322486272,77242367),
  (322486272,238485503),
  (322486272,319107071),
  (725594112,678918143),
  (2448880128,1635394235),
  (322486272,90777371),
  (322486272,252020507),
  (3673320192,2094559259),
  (3673320192,1414314779),
  (214990848,29067035),
  (214990848,136562459),
  (95551488,26855195),
  (95551488,74630939),
  (214990848,49242110),
  (214990848,102989822),
  (214990848,210485246)]

def library : List (List (List Row)) := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15]
theorem all_words : library.all (fun p => p.all (fun g => g.all verified))=true := by
  simp only [library,List.all_cons,List.all_nil,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,Bool.and_self]

theorem covered (e q t : ℕ) (page : List (List Row)) (group : List Row) (r : Row)
    (pm : page∈library) (gm : group∈page) (rm : r∈group)
    (fit : 8≤e) (even : e%2=0) (qf : 3*q+1=2^e) :
    let Y := r.rep+r.stride*t
    Y≤6*((q+127)/128)-4 → Route q (1024*Y) Y := by
  intro Y band
  have pv := List.all_eq_true.mp all_words page pm
  have gv := List.all_eq_true.mp pv group gm
  exact row_route q t r (List.all_eq_true.mp gv r rm) (band_room e q Y fit even qf band)

end CollatzNextBandRows
