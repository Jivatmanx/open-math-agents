import CollatzCutoff64
import CollatzFirstCrossing

/-! Reflect strict unit descent using one fixed box. The cover proof splits
the input parameter into even/odd or into its three ternary residues. -/
namespace CollatzUnitWords
open CollatzCutoff64 CollatzStrongInduction CollatzMersenneHeight
open CollatzTriplingCertificate (Line Op)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 100000

def Step (n q B : ℕ) : Prop := 0<n → n%3≠0 → 36*n+31<q → 1297*n≤B →
  (∀ s, 0<s → s<n → s%3≠0 → Route q B s) → Route q B n

def Covers (r m : ℕ) := ∀ t q B, Step (r+m*t) q B

private def checkWord (goal : Line) : List Op → Line → Bool
  | [],s => decide (0<s.base ∧ 0<s.slope ∧ s.base<goal.base ∧ s.slope≤goal.slope ∧
      s.base%3≠0 ∧ s.slope%3=0)
  | op::w,y =>
    let x := prev op y
    decide (0<y.base ∧ 0<y.slope ∧ cap 1 1297 y goal ∧ legal x y goal op ∧
      (op=.triple → x.base≤36*goal.base+31 ∧ x.slope≤36*goal.slope)) && checkWord goal w x

def check (r m : ℕ) (w : String) :=
  checkWord ⟨r,m⟩ (operations ⟨m,r,w⟩) ⟨r,m⟩

private theorem follow (goal : Line) (w : List Op) (y : Line) (t q B : ℕ)
    (ok : checkWord goal w y=true) (fee : 36*goal.atN t+31<q) (room : 1297*goal.atN t≤B)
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
  intro t q B _ _ fee room earlier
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

theorem route_of_cover (cover : Covers 2 1) (n q B : ℕ) (pos : 0<n) (unit : n%3≠0)
    (fee : 36*n+31<q) (room : 1297*n≤B) : Route q B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n=1
    · subst n; exact Route.one (by omega)
    have h := cover (n-2) q B
    rw [show 2+1*(n-2)=n by omega] at h
    exact h pos unit fee room (fun s ps lt tag => ih s lt ps tag (by omega) (by omega))

theorem crossing_unit (t n : ℕ) (tag : n%3≠0) : (landing t n)%3≠0 := by
  induction t generalizing n with
  | zero => exact tag
  | succ t ih => apply ih; rw [shortcut]; split <;> omega

theorem normalized_unit (j : ℕ) (pos : 0<j) : (CollatzNormalizedCatalogue.X j)%3=1 := by
  cases j with
  | zero => omega
  | succ i =>
    have f := CollatzFirstCrossing.native_form (i+1)
    rw [pow_succ] at f
    omega

end CollatzUnitWords
