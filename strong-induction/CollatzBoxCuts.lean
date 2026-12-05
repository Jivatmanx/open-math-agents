import CollatzCrossingBox

/-! Finite path-versus-cut duality in the height-limited tripling graph.
The convergent control is deliberately not asserted to be a score crossing. -/
namespace CollatzBoxCuts
open CollatzStrongInduction CollatzMersenneHeight CollatzExactDepth CollatzCrossingBox

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

def Closed (q B : ℕ) (S : Finset ℕ) : Prop :=
  1∈S ∧ (∀ x ∈ Finset.Icc 1 B,
    (shortcut x≤B → (x∈S ↔ shortcut x∈S)) ∧
    (x<q → x%6=1 → 3*x≤B → x∈S → 3*x∈S))

instance (q B : ℕ) (S : Finset ℕ) : Decidable (Closed q B S) := by unfold Closed; infer_instance

private theorem route_pos {q B x : ℕ} (p : Route q B x) : 0<x := by
  induction p with
  | one => decide
  | forward _ _ ih => exact CollatzLateBase.step_pos ih
  | @backward x _ _ ih =>
    by_contra! neg
    rw [show x=0 by omega] at ih
    change 0<0 at ih; omega
  | triple _ _ tag _ _ => omega

theorem cut_sound {q B : ℕ} {S : Finset ℕ} (closed : Closed q B S)
    {y : ℕ} (path : Route q B y) : y∈S := by
  induction path with
  | one => exact closed.1
  | @forward x old top ih =>
    exact ((closed.2 x (Finset.mem_Icc.mpr ⟨route_pos old,route_cap old⟩)).1 top).mp ih
  | @backward x old top ih =>
    have pos := route_pos (Route.backward old top)
    exact ((closed.2 x (Finset.mem_Icc.mpr ⟨pos,top⟩)).1 (route_cap old)).mpr ih
  | @triple x old small tag top ih =>
    exact (closed.2 x (Finset.mem_Icc.mpr ⟨route_pos old,route_cap old⟩)).2 small tag top ih

theorem no_route_iff_cut (q B y : ℕ) (bp : 1≤B) :
    ¬Route q B y ↔ ∃ S∈(Finset.range (B+1)).powerset, Closed q B S ∧ y∉S := by
  constructor
  · intro none
    classical
    let S := (Finset.range (B+1)).filter (fun x => Route q B x)
    have member (x : ℕ) : x∈S ↔ Route q B x := by
      simp only [S,Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h => ⟨by have := route_cap h; omega,h⟩⟩
    refine ⟨S,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_,fun h => none ((member y).mp h)⟩
    refine ⟨(member 1).mpr (Route.one bp),?_⟩
    intro i ii
    have bound := (Finset.mem_Icc.mp ii).2
    constructor
    · intro cap
      rw [member,member]
      exact ⟨fun h => Route.forward h cap,fun h => Route.backward h (by omega)⟩
    · intro small tag cap h
      exact (member _).mpr (Route.triple ((member _).mp h) small tag cap)
  · rintro ⟨S,_,closed,out⟩ path
    exact out (cut_sound closed path)

/-- A slow but total decision by finite cuts. The companion program uses
directed BFS or the quotient by ordinary connected components instead. -/
private def cutSet (q B y : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (B+1)).powerset.filter (fun S : Finset ℕ => Closed q B S ∧ y∉S)

def boxAnswer (q B y : ℕ) : Bool := decide (cutSet q B y=∅)

theorem boxAnswer_correct (q B y : ℕ) (bp : 1≤B) :
    boxAnswer q B y=true ↔ Route q B y := by
  classical
  rw [boxAnswer,decide_eq_true_eq]
  constructor
  · intro empty
    by_contra bad
    obtain ⟨S,mem,cl,out⟩ := (no_route_iff_cut q B y bp).mp bad
    have sm : S∈cutSet q B y := Finset.mem_filter.mpr ⟨mem,cl,out⟩
    rw [empty] at sm; exact Finset.notMem_empty _ sm
  · intro path
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S sm
    have h := Finset.mem_filter.mp sm
    exact h.2.2 (cut_sound h.2.1 path)

/-- The old orbit prefix may need its own larger cap when it is appended. -/
theorem rewind (q B A t n : ℕ) (atEnd : Route q B (landing t n)) (prefixBound : Stays A t n) :
    Route q (max B A) n := by
  induction t generalizing n with
  | zero => exact cap_mono atEnd (le_max_left _ _)
  | succ t ih =>
    have prior := ih (shortcut n) atEnd (fun i le => prefixBound (i+1) (by omega))
    have bound := prefixBound 0 (by omega)
    exact Route.backward prior (bound.trans (le_max_right _ _))

def Ordinary (B n : ℕ) := ∃ t, landing t n=1 ∧ Stays B t n

private theorem zero_stays {B x : ℕ} (small : x≤B) : Stays B 0 x := by
  intro i hi
  have zero : i=0 := by omega
  subst i; exact small

private theorem ordinary_back (B x : ℕ) (top : x≤B) (h : Ordinary B (shortcut x)) : Ordinary B x := by
  obtain ⟨t,hit,small⟩ := h
  refine ⟨t+1,hit,?_⟩
  intro i hi
  cases i with
  | zero => exact top
  | succ i => exact small i (by omega)

private theorem ordinary_forward (B x : ℕ) (top : shortcut x≤B) (h : Ordinary B x) :
    Ordinary B (shortcut x) := by
  obtain ⟨t,hit,small⟩ := h
  cases t with
  | zero =>
    change x=1 at hit; subst x
    refine ⟨1,by decide,?_⟩
    intro i le
    interval_cases i <;> first | exact top | exact small 0 (le_refl _)
  | succ t => exact ⟨t,hit,fun i le => small (i+1) (by omega)⟩

/-- If all permitted triple outputs already lie in the root's ordinary
component, every route in the box remains in that component. -/
theorem ordinary_component_cut (q B n : ℕ)
    (outputs : ∀ b, b<q → b%6=1 → 3*b≤B → Ordinary B (3*b)) :
    Route q B n → Ordinary B n := by
  intro path
  induction path with
  | one h => exact ⟨0,rfl,zero_stays h⟩
  | forward _ top ih => exact ordinary_forward _ _ top ih
  | backward _ top ih => exact ordinary_back _ _ top ih
  | triple _ small tag top _ => exact outputs _ small tag top

private def smallHit : ℕ → ℕ → ℕ → Bool
  | 0,B,x => decide (x=1 ∧ x≤B)
  | t+1,B,x => decide (x≤B) && (decide (x=1) || smallHit t B (shortcut x))

private theorem smallHit_sound (t B x : ℕ) (h : smallHit t B x=true) : Ordinary B x := by
  induction t generalizing x with
  | zero =>
    have k := of_decide_eq_true h
    exact ⟨0,k.1,zero_stays k.2⟩
  | succ t ih =>
    simp only [smallHit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h.2 with eq|more
    · exact ⟨0,eq,zero_stays h.1⟩
    · exact ordinary_back _ _ h.1 (ih _ more)

/-- Method control only. With q=85 this is a convergent, crossing-band
integer that cannot be reached under its own 1024-fold height cap. -/
theorem negative_control :
    let y := 3932159
    let B := 1024*y
    CollatzStrongInduction.Good y ∧ y%3=2 ∧ 3*2^20<y ∧ y<2^22 ∧ ¬Route 85 B y := by
  intro y B
  have hit : landing 187 y=1 := by decide +kernel
  refine ⟨(landing_good _ _).mpr (hit.symm ▸ good_one),by decide,by decide,by decide,?_⟩
  have rows : ∀ b : Fin 85, b.val%6=1 → smallHit 77 4616 (3*b.val)=true := by decide +kernel
  have base (b : ℕ) (le : b<85) (tag : b%6=1) : Ordinary B (3*b) := by
    obtain ⟨t,finish,inside⟩ := smallHit_sound _ _ _ (rows ⟨b,le⟩ tag)
    exact ⟨t,finish,fun i bound => (inside i bound).trans (by decide)⟩
  intro path
  obtain ⟨t,endp,inside⟩ := ordinary_component_cut 85 B y (fun b le tag _ => base b le tag) path
  have early : ∀ i : Fin 18, landing i.val y≠1 := by decide +kernel
  have late : 18≤t := by
    by_contra! short
    exact early ⟨t,short⟩ endp
  have overshoot : B<landing 18 y := by decide +kernel
  exact (not_lt_of_ge (inside 18 late)) overshoot

end CollatzBoxCuts
