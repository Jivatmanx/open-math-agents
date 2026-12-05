import CollatzStrongInduction
import Mathlib.Tactic

/-! Independent verification of the 432 supplied route words. The input
file valuation_one_certificate.py has SHA-256
8a4a1b5d310be132a7439b203069e1f51c5505fa57f0a8d687155c6e4d0ee33e.
Only the numerical routes are used. All semantic deductions go forwards. -/
namespace CollatzTriplingCertificate
open CollatzStrongInduction

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

structure Line where
  base : ℕ
  slope : ℕ
  deriving DecidableEq

def Line.atN (x : Line) (t : ℕ) := x.base+x.slope*t

inductive Op where
  | double | halve | odd | parent | triple | invalid
  deriving DecidableEq

private def decode : Char → Op
  | 'D' => .double
  | 'H' => .halve
  | 'O' => .odd
  | 'I' => .parent
  | 'C' => .triple
  | _ => .invalid

private def next (x : Line) : Op → Line
  | .double => ⟨2*x.base,2*x.slope⟩
  | .halve => ⟨x.base/2,x.slope/2⟩
  | .odd => ⟨(3*x.base+1)/2,3*x.slope/2⟩
  | .parent => ⟨(2*x.base-1)/3,2*x.slope/3⟩
  | .triple => ⟨3*x.base,3*x.slope⟩
  | .invalid => x

private def back (op : Op) (x : Line) : Line :=
  match op with
  | .double => next x .halve
  | .halve => next x .double
  | .odd => next x .parent
  | .parent => next x .odd
  | .triple => ⟨x.base/3,x.slope/3⟩
  | .invalid => x

private def cap (K : ℕ) (x target : Line) : Prop :=
  79*x.base≤K*target.base ∧ 79*x.slope≤K*target.slope

private instance (K : ℕ) (x target : Line) : Decidable (cap K x target) := by unfold cap; infer_instance

private def valid (x target : Line) : Op → Prop
  | .double => True
  | .halve => x.base%2=0 ∧ x.slope%2=0
  | .odd => x.base%2=1 ∧ x.slope%2=0
  | .parent => x.base%3=2 ∧ x.slope%3=0
  | .triple => x.base%6=1 ∧ x.slope%6=0 ∧ cap 9031 x target
  | .invalid => False

private instance (x target : Line) (op : Op) : Decidable (valid x target op) := by
  cases op <;> unfold valid <;> infer_instance

private def frame (x target : Line) : Prop := 0<x.base ∧ 0<x.slope ∧ cap 115748 x target
private instance (x target : Line) : Decidable (frame x target) := by unfold frame; infer_instance

private def traceOK (target : Line) : List Op → Line → Bool
  | [],x => decide (frame x target ∧ x=target)
  | op::rest,x => decide (frame x target ∧ valid x target op) && traceOK target rest (next x op)

private theorem cap_at {K : ℕ} {x target : Line} (c : cap K x target) (t : ℕ) :
    79*x.atN t≤K*target.atN t := by
  obtain ⟨a,b⟩ := c; dsimp only [Line.atN]
  nlinarith only [a,Nat.mul_le_mul_right t b]

private theorem odd_equiv {x y : ℕ} (e : 3*x+1=2*y) : Good x ↔ Good y := by
  have st : shortcut x=y := by rw [shortcut,if_neg (by omega),e]; omega
  simpa only [st] using shortcut_good x

private theorem forward (target x : Line) (t : ℕ) (op : Op) (guard : valid x target op)
    (prior : ∀ q, 79*q≤9031*target.atN t → q%6=1 → Good q → Good (3*q))
    (known : Good (x.atN t)) : Good ((next x op).atN t) := by
  cases op with
  | double =>
    have eq : (next x .double).atN t=2*x.atN t := by dsimp [next,Line.atN]; ring
    rw [eq]; exact (even_step _).mpr known
  | halve =>
    obtain ⟨a,b⟩ := guard
    have eq : 2*(next x .halve).atN t=x.atN t := by
      dsimp [next,Line.atN]
      nlinarith only [show 2*(x.base/2)=x.base by omega,
        congrArg (fun z : ℕ => z*t) (show 2*(x.slope/2)=x.slope by omega)]
    exact (even_step _).mp (Eq.mpr (congrArg Good eq) known)
  | odd =>
    obtain ⟨a,b⟩ := guard
    apply (odd_equiv (x:=x.atN t) (y:=(next x .odd).atN t) ?_).mp known
    dsimp [Line.atN,next]
    nlinarith only [show 2*((3*x.base+1)/2)=3*x.base+1 by omega,
      congrArg (fun z : ℕ => z*t) (show 2*(3*x.slope/2)=3*x.slope by omega)]
  | parent =>
    obtain ⟨a,b⟩ := guard
    apply (odd_equiv (x:=(next x .parent).atN t) (y:=x.atN t) ?_).mpr known
    dsimp [Line.atN,next]
    nlinarith only [show 3*((2*x.base-1)/3)+1=2*x.base by omega,
      congrArg (fun z : ℕ => z*t) (show 3*(2*x.slope/3)=2*x.slope by omega)]
  | triple =>
    obtain ⟨a,b,c⟩ := guard
    have cls : x.atN t%6=1 := by
      dsimp only [Line.atN]; simp [Nat.add_mod,Nat.mul_mod,a,b]
    have eq : (next x .triple).atN t=3*x.atN t := by dsimp [next,Line.atN]; ring
    rw [eq]; exact prior _ (cap_at c t) cls known
  | invalid => exact False.elim guard

private theorem valid_path (target x : Line) (w : List Op) (t : ℕ) (ok : traceOK target w x=true)
    (prior : ∀ q, 79*q≤9031*target.atN t → q%6=1 → Good q → Good (3*q))
    (known : Good (x.atN t)) : Good (target.atN t) := by
  induction w generalizing x with
  | nil =>
    have h : frame x target ∧ x=target := of_decide_eq_true ok
    exact h.2 ▸ known
  | cons op tail ih =>
    simp only [traceOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih (next x op) ok.2 (forward target x t op ok.1.2 prior known)

def vertices : List Op → Line → List Line
  | [],x => [x]
  | op::w,x => x::vertices w (next x op)

private theorem trace_heights (target x : Line) (w : List Op) (ok : traceOK target w x=true) :
    ∀ y∈vertices w x, frame y target := by
  induction w generalizing x with
  | nil =>
    have h : frame x target ∧ x=target := of_decide_eq_true ok
    simpa [vertices] using h.1
  | cons op tail ih =>
    simp only [traceOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro y hy
    rcases List.mem_cons.mp hy with eq|later
    · exact eq.symm ▸ ok.1.1
    · exact ih _ ok.2 _ later

/-- Supplied exceptional words. The other representatives use the three elementary rules. -/
private def listed : ℕ → String
  | 3 | 39 | 75 | 111 | 147 | 183 | 219 | 255 | 291 | 327 | 363 | 399 => "C"
  | 7 => "DDDDDIDIDDICOOOHOHHHHIDDIDIDIIICOHHHHHHH"
  | 15 => "DDDDICODDIDIICOHOHCOHOHHHHIIIDDIDICOOHHICOHOHHHHIIII"
  | 19 | 51 | 99 | 115 | 163 | 195 | 243 | 307 | 339 | 387 | 403 => "DDII"
  | 27 | 135 | 351 => "DDIDICOOHHICOHHII"
  | 31 | 67 | 103 | 139 | 175 | 211 | 247 | 283 | 319 | 355 | 391 | 427 => "OOH"
  | 43 | 151 | 259 | 367 => "COH"
  | 55 | 271 | 379 => "COOHHI"
  | 63 => "DDICODDIDIICOHOHCOHOHHHHIIII"
  | 79 => "OODDDDIDDDICOOOOHHIDIIIDIDIIICOHHHHIDICOOHHIDIDICOOHHHHHHHHI"
  | 87 => "DDDDIDICOOHHICOHHIDDIDICOOHHIDIDICOOHHHHHHIICOHHII"
  | 91 | 235 => "COOOHHIDII"
  | 123 => "DDDDICODDIDIICOHOHCOHOHHHHIIIDDIDICOOHHIDIDICOOHHHHHHOHHIDII"
  | 127 | 343 => "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHI"
  | 159 => "DDDDIDDDICOOOOHHICOHOHHHHIIIIICOHHII"
  | 171 | 279 => "DDIDDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHICOHHII"
  | 187 => "DDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDII"
  | 199 | 415 => "DDDICOOOOHHIDIIICOHHHHI"
  | 207 => "DDICODDICOOOHHIDIICOHOHHHHIIII"
  | 223 => "ODDDDIDIDDICOOOHOHHHHIDDIDIDIIICOHHHHHHH"
  | 231 => "DDDDICODDIDIICOHOHCOHOHHHHIIIDDIDICOOHHIDIDICOOHHHHHHIICOHHII"
  | 267 => "DDDDIDDDICOOOOHHIDIIICOHHHHIDICODDIDIICOHOHOOHHHHHHHHIDII"
  | 295 => "DDDDICODDICOOOHHOHHOHHIDDDIDIIDIIICOHHHHICOHHIDDIDICOOHHIDIDICOOHHHHHHHHI"
  | 303 => "DDDDIDICOOHHICOHHIDDIDICOOHHICOHOHHHHIIII"
  | 315 | 423 => "DDIDDDICOOOOHHIDIIICOHHHHICOHHII"
  | 331 => "CODDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDII"
  | 375 => "DDDDIDDDICOOOOHHIDIIICOHHIDDIDICOOHHOHHICOHOHHHHIIIICOHHII"
  | 411 => "DDDDIDICOOHHICOHHIDDIDICOOHHIDIDICOOHHHHHHOHHIDII"
  | _ => ""

def word (r : ℕ) : String :=
  if r%2=0 then "D" else if r%4=1 then "DI" else if r%3=2 then "O" else listed r

def ops (r : ℕ) := (word r).toList.map decode
def target (r : ℕ) : Line := ⟨r,432⟩
def source (r : ℕ) := (ops r).foldr back (target r)

def rowOK (r : ℕ) : Bool :=
  let x := source r
  decide (0<x.base ∧ x.base<r ∧ 0<x.slope ∧ x.slope≤432) && traceOK (target r) (ops r) x

theorem all_432 : (List.range 432).all (fun i => rowOK (i+2))=true := by decide +kernel

private theorem row_ok (r : ℕ) (lo : 2≤r) (hi : r≤433) : rowOK r=true := by
  have h := List.all_eq_true.mp all_432 (r-2) (List.mem_range.mpr (by omega))
  simpa only [show r-2+2=r by omega] using h

theorem height_bound (r t : ℕ) (lo : 2≤r) (hi : r≤433) (y : Line)
    (hy : y∈vertices (ops r) (source r)) :
    0<y.atN t ∧ 79*y.atN t≤115748*(r+432*t) := by
  have ok := row_ok r lo hi
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pos,_,c⟩ := trace_heights _ _ _ ok.2 y hy
  exact ⟨by dsimp [Line.atN]; omega,cap_at c t⟩

theorem sharp_cutoff (N : ℕ)
    (prior : ∀ q, 79*q≤9031*N → q%6=1 → Good q → Good (3*q)) : Through N := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos bounded
    by_cases base : n=1
    · exact base.symm ▸ good_one
    let r := (n-2)%432+2
    let t := (n-2)/432
    have rep : (target r).atN t=n := by
      dsimp [target,Line.atN,r,t]; have := Nat.mod_add_div (n-2) 432; omega
    have ok := row_ok r (by dsimp [r]; omega) (by dsimp [r]; omega)
    simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,b,_,d⟩ := ok.1
    have srcpos : 0<(source r).atN t := by dsimp only [Line.atN]; omega
    have small : (source r).atN t<n := by
      change r+432*t=n at rep; dsimp only [Line.atN]
      have le := Nat.mul_le_mul_right t d; omega
    have start := ih _ small srcpos (small.le.trans bounded)
    have pg : ∀ q, 79*q≤9031*(target r).atN t → q%6=1 → Good q → Good (3*q) := by
      rw [rep]; intro q c; exact prior q (c.trans (Nat.mul_le_mul_left 9031 bounded))
    exact Eq.mp (congrArg Good rep) (valid_path _ _ _ t ok.2 pg start)

theorem bounded_cutoff (N : ℕ)
    (prior : ∀ q, 1≤q → q≤128*N → q%6=1 → Good q → Good (3*q)) : Through N := by
  apply sharp_cutoff N
  intro q cap cls
  exact prior q (by omega) (by omega) cls

def Prior (q : ℕ) := ∀ p, p<q → p%6=1 → Good p → Good (3*p)
def Failure (q : ℕ) := q%6=1 ∧ Good q ∧ ¬Good (3*q)

theorem least_failure (fail : ∃ q, Failure q) : ∃ q, Failure q ∧ Prior q := by
  classical
  refine ⟨Nat.find fail,Nat.find_spec fail,?_⟩
  intro p small cls g; by_contra bad
  exact Nat.find_min fail small ⟨cls,g,bad⟩

theorem below_least {q n : ℕ} (prior : Prior q) (pos : 0<n) (small : 128*n<q) : Good n :=
  bounded_cutoff n (fun p _ bound cls => prior p (by omega) cls) n pos (le_refl _)

theorem all_iff_tripling : (∀ n, 0<n → Good n) ↔
    (∀ p, p%6=1 → Good p → Good (3*p)) := by
  constructor
  · intro all p c _; exact all _ (by omega)
  · intro h n pos; exact bounded_cutoff n (fun p _ _ => h p) n pos (le_refl _)

end CollatzTriplingCertificate
