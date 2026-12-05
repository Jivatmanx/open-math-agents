import CollatzCrossingBox
import UnitRayModel

/-! Soundness of the affine cut verifier. The set is closed against each
incoming graph edge; a permitted triple is used only in its forward direction. -/
namespace CollatzUnitCut
open UnitRay CollatzStrongInduction CollatzMersenneHeight
set_option autoImplicit false

def InCut (d : Bank) (t x : ℕ) := ∃ l, has d l=true ∧ val l t=x

private theorem all_member {f : Line → Bool} {x : Line} (d : Bank)
    (all : every f d=true) (mem : has d x=true) : f x=true := by
  induction d with
  | empty => simp [has] at mem
  | node k l r il ir =>
    simp only [every,Bool.and_eq_true] at all
    by_cases h : x.base<k.base
    · exact il all.2.1 (by simpa only [has,if_pos h] using mem)
    by_cases h' : k.base<x.base
    · exact ir all.2.2 (by simpa only [has,if_neg h,if_pos h'] using mem)
    have base : x.base=k.base := by omega
    have slope : x.slope=k.slope := by simpa only [has,if_neg h,if_neg h',decide_eq_true_eq] using mem
    have eq : x=k := by cases x; cases k; congr
    rw [eq]; exact all.1

private theorem linear (y x : Line) (d a b c t : ℕ)
    (base : d*y.base+b=a*x.base+c) (slope : d*y.slope=a*x.slope) :
    d*val y t+b=a*val x t+c := by
  unfold val
  nlinarith only [base,congrArg (fun v : ℕ => v*t) slope]

private theorem strict_at (n x : Line) (a b t : ℕ)
    (hb : a*n.base<b*x.base) (hs : a*n.slope≤b*x.slope) : a*val n t<b*val x t := by
  unfold val
  nlinarith only [hb,Nat.mul_le_mul_right t hs]

private theorem above_fee (n x : Line) (t : ℕ)
    (hb : 36*n.base+30<x.base) (hs : 36*n.slope≤x.slope) : 36*val n t+30<val x t := by
  unfold val
  nlinarith only [hb,Nat.mul_le_mul_right t hs]

private theorem same_mod (l : Line) (t m : ℕ) (h : l.slope%m=0) :
    val l t%m=l.base%m := by simp [val,Nat.add_mod,Nat.mul_mod,h]

private theorem member_bound {d : Bank} {n : Line} {t x : ℕ}
    (all : every (check d n) d=true) (mem : InCut d t x) : val n t≤x := by
  obtain ⟨l,found,eq⟩ := mem
  have ok : valid d n l := of_decide_eq_true (all_member d all found)
  rw [←eq]; unfold val
  exact Nat.add_le_add ok.1 (Nat.mul_le_mul_right t ok.2.1)

private theorem use_link {d : Bank} {n l : Line} {t B x : ℕ} (lim : B≤1600*val n t)
    (h : linked d n l) (eq : val l t=x) (small : x≤B) : InCut d t x := by
  rcases h with inside|outside
  · exact ⟨l,inside,eq⟩
  · have lt := strict_at n l 1600 1 t (by simpa using outside.1) (by simpa using outside.2)
    omega

private theorem take_step {d : Bank} {n : Line} {t B x : ℕ}
    (all : every (check d n) d=true) (lim : B≤1600*val n t)
    (mem : InCut d t x) (small : shortcut x≤B) : InCut d t (shortcut x) := by
  obtain ⟨l,found,eq⟩ := mem
  have ok : valid d n l := of_decide_eq_true (all_member d all found)
  obtain ⟨_,_,unit,_,edge,_,_⟩ := ok
  have residue := same_mod l t 2 (by omega)
  apply use_link lim edge _ small
  by_cases ev : l.base%2=0
  · have arith := linear (step l) l 2 1 0 0 t (by simp only [step,if_pos ev]; omega)
        (by simp only [step,if_pos ev]; omega)
    rw [shortcut,if_pos (show x%2=0 by omega)]; omega
  · have arith := linear (step l) l 2 3 0 1 t (by simp only [step,if_neg ev]; omega)
        (by simp only [step,if_neg ev]; omega)
    rw [shortcut,if_neg (show x%2≠0 by omega)]; omega

private theorem take_parent {d : Bank} {n : Line} {t B x : ℕ}
    (all : every (check d n) d=true) (lim : B≤1600*val n t)
    (mem : InCut d t (shortcut x)) (small : x≤B) : InCut d t x := by
  obtain ⟨l,found,eq⟩ := mem
  have ok : valid d n l := of_decide_eq_true (all_member d all found)
  obtain ⟨_,_,unit,tw,_,parent,_⟩ := ok
  by_cases ev : x%2=0
  · rw [shortcut,if_pos ev] at eq
    apply use_link lim tw _ small
    have arith := linear (twice l) l 1 2 0 0 t (by simp [twice]) (by simp [twice])
    omega
  · rw [shortcut,if_neg ev] at eq
    have residue := same_mod l t 3 (by omega)
    have base : l.base%3=2 := by omega
    apply use_link lim (parent base) _ small
    have arith := linear (oddParent l) l 3 2 1 0 t (by simp only [oddParent]; omega)
        (by simp only [oddParent]; omega)
    omega

private theorem take_cofactor {d : Bank} {n : Line} {t q B x : ℕ}
    (all : every (check d n) d=true) (lim : B≤1600*val n t)
    (room : q≤36*val n t+31) (mem : InCut d t (3*x))
    (small : x≤B) (cost : x<q) (tag : x%6=1) : InCut d t x := by
  obtain ⟨l,found,eq⟩ := mem
  have ok : valid d n l := of_decide_eq_true (all_member d all found)
  obtain ⟨_,_,unit,_,_,_,triple⟩ := ok
  have residue := same_mod l t 18 unit
  have base : l.base%18=3 := by omega
  have div := linear (third l) l 3 1 0 0 t (by simp only [third]; omega)
      (by simp only [third]; omega)
  have number : val (third l) t=x := by omega
  rcases triple base with edge|expensive
  · exact use_link lim edge number small
  · have lt := above_fee n (third l) t expensive.1 expensive.2
    omega

theorem no_route_in_cut {d : Bank} {n : Line} {t q B x : ℕ}
    (all : every (check d n) d=true) (pos : 1<val n t)
    (lim : B≤1600*val n t) (room : q≤36*val n t+31)
    (route : Route q B x) : ¬InCut d t x := by
  induction route with
  | one =>
    intro mem
    exact (not_le_of_gt pos) (member_bound all mem)
  | forward old _ ih => exact fun mem => ih (take_parent all lim mem (CollatzCrossingBox.route_cap old))
  | backward old _ ih => exact fun mem => ih (take_step all lim mem (CollatzCrossingBox.route_cap old))
  | triple old cost tag _ ih =>
    exact fun mem => ih (take_cofactor all lim room mem (CollatzCrossingBox.route_cap old) cost tag)

theorem excludes_target {d : Bank} {n : Line} {t q B : ℕ}
    (all : every (check d n) d=true) (root : has d n=true) (pos : 1<val n t)
    (lim : B≤1600*val n t) (room : q≤36*val n t+31) : ¬Route q B (val n t) :=
  fun path => no_route_in_cut all pos lim room path ⟨n,root,rfl⟩

/-- An arbitrary starting point allows the stronger strict-source test. -/
inductive From (s q B : ℕ) : ℕ → Prop where
  | start (size : s≤B) : From s q B s
  | forward {x} : From s q B x → shortcut x≤B → From s q B (shortcut x)
  | back {x} : From s q B (shortcut x) → x≤B → From s q B x
  | triple {x} : From s q B x → x<q → x%6=1 → 3*x≤B → From s q B (3*x)

private theorem from_cap {s q B x : ℕ} (r : From s q B x) : x≤B := by cases r <;> assumption

theorem excludes_smaller {d : Bank} {n : Line} {t q B s : ℕ}
    (all : every (check d n) d=true) (root : has d n=true) (lower : s<val n t)
    (lim : B≤1600*val n t) (room : q≤36*val n t+31) : ¬From s q B (val n t) := by
  have claim (x : ℕ) (r : From s q B x) : ¬InCut d t x := by
    induction r with
    | start => exact fun mem => (not_le_of_gt lower) (member_bound all mem)
    | forward old _ ih => exact fun mem => ih (take_parent all lim mem (from_cap old))
    | back old _ ih => exact fun mem => ih (take_step all lim mem (from_cap old))
    | triple old cost tag _ ih =>
      exact fun mem => ih (take_cofactor all lim room mem (from_cap old) cost tag)
  exact fun r => claim _ r ⟨n,root,rfl⟩

end CollatzUnitCut
