import CollatzCrossingBox

/-! A supplementary word to Y in the next crossing band. Its source has
3*29089*S <= 64*511*Y, so the already checked 442-row route supplies S.
The enlarged charge allowed for this supplementary word is 3*b <= 64*Y. -/
namespace CollatzNextBand
open CollatzStrongInduction CollatzMersenneHeight CollatzCutoff64
open CollatzTriplingCertificate (Line Op)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 100000

private def check (target : Line) : List Op → Line → Bool
  | [],x => decide (0<x.base ∧ 0<x.slope ∧ cap (3*29089) (64*511) x target)
  | op::w,y =>
      let x := prev op y
      decide (0<y.base ∧ 0<y.slope ∧ cap 1 1024 y target ∧
        legal x y x op ∧ (op=.triple → cap 3 64 x target)) && check target w x

def verified (r : Row) := check ⟨r.rep,r.stride⟩ (operations r) ⟨r.rep,r.stride⟩

private theorem follow (target : Line) (w : List Op) (y : Line) (t q : ℕ)
    (room : 64*target.atN t<3*q) (ok : check target w y=true) :
    Route q (1024*target.atN t) (y.atN t) := by
  induction w generalizing y with
  | nil =>
    obtain ⟨p,_,lim⟩ := of_decide_eq_true ok
    have c := cap_at _ _ _ _ lim t
    have yp : 0<y.atN t := by dsimp only [Line.atN]; omega
    exact sharp_route _ _ _ yp (by omega) (by omega)
  | cons op w ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,hei,guard,small⟩ := ok.1
    have height := cap_at _ _ _ _ hei t
    apply apply_edge op _ _ _ t _ _ guard (by omega) _ (ih _ ok.2)
    intro isC
    have c := cap_at _ _ _ _ (small isC) t
    omega

theorem row_route (q t : ℕ) (r : Row) (ok : verified r=true) :
    let Y := r.rep+r.stride*t
    64*Y<3*q → Route q (1024*Y) Y := by
  intro Y room
  exact follow ⟨r.rep,r.stride⟩ (operations r) ⟨r.rep,r.stride⟩ t q room ok

theorem band_room (e q Y : ℕ) (fit : 8≤e) (even : e%2=0) (qf : 3*q+1=2^e)
    (band : Y≤6*((q+127)/128)-4) : 64*Y<3*q := by
  have formula := CollatzFirstCrossing.cutoff_formula e q fit even qf
  have split : 2^e=128*2^(e-7) := by
    rw [show 128=(2:ℕ)^7 by decide,←pow_add,show 7+(e-7)=e by omega]
  omega

end CollatzNextBand
