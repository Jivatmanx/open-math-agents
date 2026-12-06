import CollatzCutoff64
import CollatzCrestDescent

/-! Soundness of the finite route check with strictly forward tripling at 7 mod 12. -/
namespace CollatzOneOddWords
open CollatzStrongInduction CollatzCutoff64 CollatzCrest
open CollatzTriplingCertificate (Line Op)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

inductive Path (fee box : ℕ) : ℕ → Prop where
  | root (room : 1≤box) : Path fee box 1
  | go {x} (p : Path fee box x) (room : shortcut x≤box) : Path fee box (shortcut x)
  | back {x} (p : Path fee box (shortcut x)) (room : x≤box) : Path fee box x
  | pay {b} (p : Path fee box b) (tag : b%12=7) (cost : b≤fee)
      (room : 3*b≤box) : Path fee box (3*b)

theorem sound {fee box n : ℕ} (p : Path fee box n)
    (prior : ∀ b, b≤fee → b%12=7 → Phi b) : Good n := by
  induction p with
  | root => exact good_one
  | @go x _ _ ih => exact (shortcut_good x).mp ih
  | @back x _ _ ih => exact (shortcut_good x).mpr ih
  | @pay b _ tag cost _ ih => exact prior b cost tag ih

private def halves (x y : Line) := x.base=2*y.base ∧ x.slope=2*y.slope
private def odds (x y : Line) := x.base%2=1 ∧ x.slope%2=0 ∧
  2*y.base=3*x.base+1 ∧ 2*y.slope=3*x.slope
private def edge (x y goal : Line) : Op → Prop
  | .double => halves y x
  | .halve => halves x y
  | .odd => odds x y
  | .parent => odds y x
  | .triple => x.base%12=7 ∧ x.slope%12=0 ∧ y.base=3*x.base ∧
      y.slope=3*x.slope ∧ cap 1 128 x goal
  | .invalid => False
private instance (x y g : Line) (op : Op) : Decidable (edge x y g op) := by
  cases op <;> simp only [edge,halves,odds] <;> infer_instance

private theorem halfAt (x y : Line) (h : halves x y) (t : ℕ) :
    shortcut (x.atN t)=y.atN t := by
  have eq : x.atN t=2*y.atN t := by dsimp only [Line.atN]; rw [h.1,h.2]; ring
  rw [eq]; simp [shortcut]

private theorem oddAt (x y : Line) (h : odds x y) (t : ℕ) :
    shortcut (x.atN t)=y.atN t := by
  obtain ⟨p,s,a,b⟩ := h
  have od : x.atN t%2=1 := by simp [Line.atN,Nat.add_mod,Nat.mul_mod,p,s]
  have eq : 2*y.atN t=3*x.atN t+1 := by
    dsimp only [Line.atN]; nlinarith only [a,congrArg (fun n : ℕ => n*t) b]
  rw [shortcut,if_neg (by omega)]; omega

private theorem traverse (op : Op) (x y goal : Line) (t fee box : ℕ)
    (ok : edge x y goal op) (price : 128*goal.atN t≤fee) (room : y.atN t≤box)
    (p : Path fee box (x.atN t)) : Path fee box (y.atN t) := by
  cases op with
  | double => exact Path.back ((halfAt y x ok t).symm ▸ p) room
  | halve =>
    have eq := halfAt x y ok t
    exact eq ▸ Path.go p (eq.symm ▸ room)
  | odd =>
    have eq := oddAt x y ok t
    exact eq ▸ Path.go p (eq.symm ▸ room)
  | parent => exact Path.back ((oddAt y x ok t).symm ▸ p) room
  | triple =>
    obtain ⟨cls,st,base,sl,feeG⟩ := ok
    have tag : x.atN t%12=7 := by simp [Line.atN,Nat.add_mod,Nat.mul_mod,cls,st]
    have eq : y.atN t=3*x.atN t := by dsimp only [Line.atN]; rw [base,sl]; ring
    have c := cap_at _ _ _ _ feeG t
    rw [eq] at room ⊢
    exact Path.pay p tag (by omega) room
  | invalid => exact False.elim ok

private def scan (goal : Line) : List Op → Line → Bool
  | [],s => decide (0<s.base ∧ 0<s.slope ∧ s.base<goal.base ∧ s.slope≤goal.slope)
  | op::w,y => let x := prev op y
               decide (0<y.base ∧ 0<y.slope ∧ cap 1 4096 y goal ∧ edge x y goal op) && scan goal w x

def check (r m : ℕ) (w : String) :=
  scan ⟨r,m⟩ (operations ⟨m,r,w⟩) ⟨r,m⟩

def Covers (r m : ℕ) := ∀ t fee box,
  128*(r+m*t)≤fee → 4096*(r+m*t)≤box →
  (∀ s, 0<s → s<r+m*t → Path fee box s) → Path fee box (r+m*t)

private theorem follow (goal : Line) (w : List Op) (y : Line) (t fee box : ℕ)
    (hit : scan goal w y=true) (price : 128*goal.atN t≤fee) (room : 4096*goal.atN t≤box)
    (earlier : ∀ s, 0<s → s<goal.atN t → Path fee box s) : Path fee box (y.atN t) := by
  induction w generalizing y with
  | nil =>
    obtain ⟨pos,_,base,sl⟩ := of_decide_eq_true hit
    apply earlier
    · dsimp only [Line.atN]; omega
    · dsimp only [Line.atN]; have v := Nat.mul_le_mul_right t sl; omega
  | cons op w ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨_,_,height,guard⟩ := hit.1
    have fit := cap_at _ _ _ _ height t
    exact traverse op _ _ _ t fee box guard price (by omega) (ih _ hit.2)

theorem word (r m : ℕ) (w : String) (ok : check r m w=true) : Covers r m := by
  intro t fee box a b h
  exact follow ⟨r,m⟩ (operations ⟨m,r,w⟩) ⟨r,m⟩ t fee box ok a b h

private theorem splitAt (r m t k j : ℕ) (eq : t%k=j) :
    r+m*t=(r+j*m)+(k*m)*(t/k) := by
  have rep := Nat.mod_add_div t k
  calc
    r+m*t=r+m*(j+k*(t/k)) := by rw [←eq,rep]
    _=_ := by ring

theorem two (r m : ℕ) (a : Covers r (2*m)) (b : Covers (r+m) (2*m)) : Covers r m := by
  intro t fee box
  rcases Nat.mod_two_eq_zero_or_one t with h|h
  · simpa only [splitAt r m t 2 0 h,zero_mul,Nat.add_zero] using a (t/2) fee box
  · simpa only [splitAt r m t 2 1 h,one_mul] using b (t/2) fee box

theorem three (r m : ℕ) (a : Covers r (3*m)) (b : Covers (r+m) (3*m))
    (c : Covers (r+2*m) (3*m)) : Covers r m := by
  intro t fee box
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
  · simpa only [splitAt r m t 3 0 h,zero_mul,Nat.add_zero] using a (t/3) fee box
  · simpa only [splitAt r m t 3 1 h,one_mul] using b (t/3) fee box
  · rw [splitAt r m t 3 2 h]; exact c (t/3) fee box

theorem rooted (full : Covers 2 1) (n fee box : ℕ) (pos : 0<n)
    (price : 128*n≤fee) (room : 4096*n≤box) : Path fee box n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n=1
    · subst n; exact Path.root (by omega)
    have c := full (n-2) fee box
    rw [show 2+1*(n-2)=n by omega] at c
    exact c price room fun s p l => ih s l p (by omega) (by omega)

def Seg (goal src dst : Line) := ∀ t fee box, 128*goal.atN t≤fee →
  4096*goal.atN t≤box → Path fee box (src.atN t) → Path fee box (dst.atN t)

private def segmentCheck (goal src : Line) : List Op → Line → Bool
  | [],y => decide (y.base=src.base ∧ y.slope=src.slope)
  | op::w,y => let x := prev op y
               decide (0<y.base ∧ 0<y.slope ∧ cap 1 4096 y goal ∧ edge x y goal op) &&
                 segmentCheck goal src w x

def segOK (goal src dst : Line) (w : String) :=
  segmentCheck goal src (operations ⟨0,0,w⟩) dst

private theorem segSound (goal src : Line) (w : List Op) (y : Line)
    (ok : segmentCheck goal src w y=true) : Seg goal src y := by
  induction w generalizing y with
  | nil =>
    obtain ⟨b,s⟩ := of_decide_eq_true ok
    intro t fee box _ _ p
    simpa only [Line.atN,b,s] using p
  | cons op w ih =>
    simp only [segmentCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,height,guard⟩ := ok.1
    intro t fee box price room path
    have fit := cap_at _ _ _ _ height t
    exact traverse op _ _ _ t fee box guard price (by omega) (ih _ ok.2 t fee box price room path)

theorem block (goal src dst : Line) (w : String) (ok : segOK goal src dst w=true) :
    Seg goal src dst := segSound goal src _ dst ok

theorem append {g a b c : Line} (ab : Seg g a b) (bc : Seg g b c) : Seg g a c :=
  fun t fee box p h a => bc t fee box p h (ab t fee box p h a)

theorem certified (r m a d : ℕ) (lt : 0<a ∧ a<r ∧ 0<d ∧ d≤m)
    (path : Seg ⟨r,m⟩ ⟨a,d⟩ ⟨r,m⟩) : Covers r m := by
  intro t fee box price room prior
  apply path t fee box price room
  have b := Nat.mul_le_mul_right t lt.2.2.2
  exact prior (a+d*t) (by omega) (by omega)

end CollatzOneOddWords
