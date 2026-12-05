import CollatzCutoff64
import CollatzFirstCrossing

/-! Reflect strict unit descent using one fixed box. The cover proof splits
the input parameter into even/odd or into its three ternary residues. -/
namespace CollatzRiseRows
open CollatzCutoff64 CollatzStrongInduction CollatzMersenneHeight
open CollatzTriplingCertificate (Line Op)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 100000

def Step (n q B : ℕ) : Prop := 0<n → n%3≠0 → (n%1296≠511 ∧ n%3888≠2239) → 32*n<q → 1024*n≤B →
  (∀ s, 0<s → s<n → s%3≠0 → Route q B s) → Route q B n

def Covers (r m : ℕ) := ∀ t q B, Step (r+m*t) q B

private def checkWord (goal : Line) : List Op → Line → Bool
  | [],s => decide (0<s.base ∧ 0<s.slope ∧ s.base<goal.base ∧ s.slope≤goal.slope ∧
      s.base%3≠0 ∧ s.slope%3=0)
  | op::w,y =>
    let x := prev op y
    decide (0<y.base ∧ 0<y.slope ∧ cap 1 1024 y goal ∧ legal x y goal op ∧
      (op=.triple → x.base≤32*goal.base ∧ x.slope≤32*goal.slope)) && checkWord goal w x

def check (r m : ℕ) (w : String) :=
  checkWord ⟨r,m⟩ (operations ⟨m,r,w⟩) ⟨r,m⟩

private theorem follow (goal : Line) (w : List Op) (y : Line) (t q B : ℕ)
    (ok : checkWord goal w y=true) (fee : 32*goal.atN t<q) (room : 1024*goal.atN t≤B)
    (earlier : ∀ s, 0<s → s<goal.atN t → s%3≠0 → Route q B s) : Route q B (y.atN t) := by
  induction w generalizing y with
  | nil =>
    obtain ⟨pos,_,base,slope,unit,div⟩ := of_decide_eq_true ok
    apply earlier
    · dsimp only [Line.atN]; omega
    · have h := Nat.mul_le_mul_right t slope
      dsimp only [Line.atN]; omega
    · simpa [Line.atN,Nat.add_mod,Nat.mul_mod,div] using unit
  | cons op w ih =>
    simp only [checkWord,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,height,edge,cost⟩ := ok.1
    have h := cap_at _ _ _ _ height t
    apply apply_edge op _ _ _ t q B edge (by omega) _ (ih _ ok.2)
    intro isC
    obtain ⟨base,slope⟩ := cost isC
    have v := Nat.mul_le_mul_right t slope
    dsimp only [Line.atN] at fee ⊢
    nlinarith only [fee,base,v]

theorem word (r m : ℕ) (w : String) (ok : check r m w=true) : Covers r m := by
  intro t q B _ _ _ fee room earlier
  exact follow ⟨r,m⟩ (operations ⟨m,r,w⟩) ⟨r,m⟩ t q B ok fee room earlier

theorem nonunit (r m : ℕ) (a : r%3=0) (b : m%3=0) : Covers r m := by
  intro t q B _ unit
  exact False.elim (unit (by simp [Nat.add_mod,Nat.mul_mod,a,b]))

private theorem part (r m t k j : ℕ) (eq : t%k=j) :
    r+m*t=(r+j*m)+(k*m)*(t/k) := by
  have rep := Nat.mod_add_div t k
  calc
    r+m*t=r+m*(j+k*(t/k)) := by rw [←eq,rep]
    _=_ := by ring

theorem two (r m : ℕ) (a : Covers r (2*m)) (b : Covers (r+m) (2*m)) : Covers r m := by
  intro t q B
  rcases Nat.mod_two_eq_zero_or_one t with h|h
  · simpa only [part r m t 2 0 h,zero_mul,Nat.add_zero] using a (t/2) q B
  · simpa only [part r m t 2 1 h,one_mul] using b (t/2) q B

theorem three (r m : ℕ) (a : Covers r (3*m)) (b : Covers (r+m) (3*m))
    (c : Covers (r+2*m) (3*m)) : Covers r m := by
  intro t q B
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
  · simpa only [part r m t 3 0 h,zero_mul,Nat.add_zero] using a (t/3) q B
  · simpa only [part r m t 3 1 h,one_mul] using b (t/3) q B
  · rw [part r m t 3 2 h]; exact c (t/3) q B


theorem first_hole : Covers 511 1296 := by
  intro t q B _ _ away
  exact False.elim (away.1 (by omega))

theorem second_hole : Covers 2239 3888 := by
  intro t q B _ _ away
  exact False.elim (away.2 (by omega))

end CollatzRiseRows
