import Lean

/-! Integer-affine labels for a reverse-closed set in the positive shortcut graph. -/
namespace UnitRay

structure Line where
  base : Nat
  slope : Nat
  deriving DecidableEq

def val (x : Line) (t : Nat) := x.base+x.slope*t

inductive Bank where
  | empty
  | node (key : Line) (left right : Bank)

def has : Bank → Line → Bool
  | .empty,_ => false
  | .node k l r,x => if x.base<k.base then has l x else if k.base<x.base then has r x else decide (x.slope=k.slope)

def every (f : Line → Bool) : Bank → Bool
  | .empty => true
  | .node k l r => f k && (every f l && every f r)

def twice (x : Line) : Line := ⟨2*x.base,2*x.slope⟩
def step (x : Line) : Line := if x.base%2=0 then ⟨x.base/2,x.slope/2⟩ else ⟨(3*x.base+1)/2,3*x.slope/2⟩
def oddParent (x : Line) : Line := ⟨(2*x.base-1)/3,2*x.slope/3⟩
def third (x : Line) : Line := ⟨x.base/3,x.slope/3⟩

def linked (set : Bank) (n y : Line) : Prop :=
  has set y=true ∨ (1600*n.base<y.base ∧ 1600*n.slope≤y.slope)

instance (set : Bank) (n y : Line) : Decidable (linked set n y) := by unfold linked; infer_instance

def valid (set : Bank) (n x : Line) : Prop :=
  n.base≤x.base ∧ n.slope≤x.slope ∧ x.slope%18=0 ∧
  linked set n (twice x) ∧ linked set n (step x) ∧
  (x.base%3=2 → linked set n (oddParent x)) ∧
  (x.base%18=3 → linked set n (third x) ∨
    (36*n.base+30<(third x).base ∧ 36*n.slope≤(third x).slope))

instance (set : Bank) (n x : Line) : Decidable (valid set n x) := by unfold valid; infer_instance
def check (set : Bank) (n x : Line) := decide (valid set n x)

end UnitRay
