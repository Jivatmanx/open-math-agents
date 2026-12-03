import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3

/-!
# Step H1 of opg-directed-cycle-of-length-twice-the-minimum-outdegree.R3

Credit: @Jivatmanx

`H1` asks for a directed path with `2k` arcs in a strongly connected oriented graph in which
every vertex has in- and out-degree exactly `k` (with `k ≥ 5`). This file proves a stronger
statement, Jackson's theorem (B. Jackson, Long paths and cycles in oriented graphs,
J. Graph Theory 5 (1981) 145-157): every finite oriented graph with minimum in- and out-degree
`k ≥ 1` has a directed path with `2k` arcs. Strong connectivity is not used.

Proof. Take a path `v 0, ..., v m` that cannot be lengthened, on the vertex set `S`, and
suppose `m < 2k`. All out-neighbours of `v m` and all in-neighbours of `v 0` lie in `S`.

* Endpoint lemma (`endpoint`): no vertex starts one path with `m` arcs on `S` and ends
  another. Its out- and in-neighbours would be disjoint subsets of `S` without the vertex,
  which has `m < 2k` elements.
* Rotation (`rotate`): from arcs `v m → v a` and `v b → v 0` with `1 ≤ a ≤ b < m`, the
  sequence `v (b+1) ... v m, v a ... v b, v 0 ... v (a-1)` is again a path with `m` arcs on
  `S`. With `a = 0`, the arc `v m → v 0` alone gives the cyclic shift.
* By these two facts `v m` dominates neither `v 0` nor `v 1`, and `v (m-1)` does not dominate
  `v 0`. So the index sets `A` of out-neighbours of `v m` and `B` of in-neighbours of `v 0`
  lie in `[2, m-2]`, each with at least `k` elements.
* With `γ = min A` and `ξ = max B`, counting `A` and `B + 2` inside `[γ+2, ξ]` gives `b ∈ B`
  with `γ ≤ b`, `b + 2 ≤ ξ` and `b + 2 ∈ A`. The rotations for `(γ, b)` and `(b+2, ξ)` make
  `v (b+1)` the first vertex of one path and the last vertex of the other, which contradicts
  the endpoint lemma.

A longest path exists (`Nat.findGreatest`), so it has at least `2k` arcs, and its first
`2k + 1` vertices give the required path.
-/

namespace OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3_H1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-! ### Paths indexed by natural numbers -/

/-- `f 0, f 1, ..., f m` is a directed path with `m` arcs. -/
def IsP {V : Type} (G : Digraph V) (m : ℕ) (f : ℕ → V) : Prop :=
  (∀ i j, i ≤ m → j ≤ m → f i = f j → i = j) ∧ ∀ i, i < m → G.Adj (f i) (f (i + 1))

theorem has_of_isP {V : Type} (G : Digraph V) {m : ℕ} {f : ℕ → V} (h : IsP G m f) :
    HasDirectedPathOfLength G m := by
  refine ⟨fun i => f i.val, fun i j hij => Fin.ext (h.1 _ _ i.is_le j.is_le hij), fun i => ?_⟩
  have := h.2 i.val i.isLt
  simpa using this

theorem isP_mono {V : Type} (G : Digraph V) {m n : ℕ} {f : ℕ → V} (h : IsP G m f)
    (hnm : n ≤ m) : IsP G n f :=
  ⟨fun i j hi hj => h.1 i j (by omega) (by omega), fun i hi => h.2 i (by omega)⟩

theorem isP_bound {V : Type} [Fintype V] (G : Digraph V) {m : ℕ} {f : ℕ → V}
    (h : IsP G m f) : m + 1 ≤ Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin (m + 1) => f i.val) :=
    fun i j hij => Fin.ext (h.1 _ _ i.is_le j.is_le hij)
  simpa using Fintype.card_le_of_injective _ hinj

/-- A path that cannot be lengthened has every out-neighbour of its last vertex on it. -/
theorem ext_end {V : Type} (G : Digraph V) {m : ℕ} {g : ℕ → V} (hg : IsP G m g)
    (hmax : ∀ g : ℕ → V, ¬ IsP G (m + 1) g) {w : V} (hw : G.Adj (g m) w) :
    ∃ i, i ≤ m ∧ g i = w := by
  by_contra hne
  have hne' : ∀ i, i ≤ m → g i ≠ w := fun i hi e => hne ⟨i, hi, e⟩
  apply hmax (fun i => if i ≤ m then g i else w)
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · dsimp only at hij
    by_cases hi' : i ≤ m
    · by_cases hj' : j ≤ m
      · rw [if_pos hi', if_pos hj'] at hij
        exact hg.1 i j hi' hj' hij
      · rw [if_pos hi', if_neg hj'] at hij
        exact absurd hij (hne' i hi')
    · by_cases hj' : j ≤ m
      · rw [if_neg hi', if_pos hj'] at hij
        exact absurd hij.symm (hne' j hj')
      · omega
  · dsimp only
    by_cases hi' : i + 1 ≤ m
    · rw [if_pos (by omega : i ≤ m), if_pos hi']
      exact hg.2 i (by omega)
    · have him : i = m := by omega
      subst him
      rw [if_pos (le_refl i), if_neg hi']
      exact hw

/-- A path that cannot be lengthened has every in-neighbour of its first vertex on it. -/
theorem ext_start {V : Type} (G : Digraph V) {m : ℕ} {g : ℕ → V} (hg : IsP G m g)
    (hmax : ∀ g : ℕ → V, ¬ IsP G (m + 1) g) {w : V} (hw : G.Adj w (g 0)) :
    ∃ i, i ≤ m ∧ g i = w := by
  by_contra hne
  have hne' : ∀ i, i ≤ m → g i ≠ w := fun i hi e => hne ⟨i, hi, e⟩
  apply hmax (fun i => if i = 0 then w else g (i - 1))
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · dsimp only at hij
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · omega
      · rw [if_pos hi0, if_neg hj0] at hij
        exact absurd hij.symm (hne' (j - 1) (by omega))
    · by_cases hj0 : j = 0
      · rw [if_neg hi0, if_pos hj0] at hij
        exact absurd hij (hne' (i - 1) (by omega))
      · rw [if_neg hi0, if_neg hj0] at hij
        have := hg.1 (i - 1) (j - 1) (by omega) (by omega) hij
        omega
  · dsimp only
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos rfl, if_neg (by omega)]
      simpa using hw
    · rw [if_neg hi0, if_neg (by omega)]
      have h := hg.2 (i - 1) (by omega)
      rwa [show i - 1 + 1 = i + 1 - 1 by omega] at h

/-! ### Rotations of a path -/

/-- The index map of the rotation `v (b+1) ... v m, v a ... v b, v 0 ... v (a-1)`. -/
def rot (m a b j : ℕ) : ℕ :=
  if j < m - b then j + b + 1 else if j ≤ m - a then j + a + b - m else j + a - m - 1

theorem rot_le {m a b j : ℕ} (hab : a ≤ b) (hbm : b < m) (hj : j ≤ m) : rot m a b j ≤ m := by
  unfold rot
  split_ifs <;> omega

theorem rot_inj {m a b i j : ℕ} (hab : a ≤ b) (hbm : b < m) (hi : i ≤ m) (hj : j ≤ m)
    (h : rot m a b i = rot m a b j) : i = j := by
  unfold rot at h
  split_ifs at h <;> omega

theorem rot_step {m a b j : ℕ} (hab : a ≤ b) (hbm : b < m) (hj : j < m) :
    (rot m a b (j + 1) = rot m a b j + 1 ∧ rot m a b j < m) ∨
      (rot m a b j = m ∧ rot m a b (j + 1) = a) ∨
      (rot m a b j = b ∧ rot m a b (j + 1) = 0 ∧ 1 ≤ a) := by
  unfold rot
  split_ifs <;> omega

theorem rot_zero {m a b : ℕ} (hbm : b < m) : rot m a b 0 = b + 1 := by
  unfold rot
  rw [if_pos (by omega)]
  omega

theorem rot_last {m a b : ℕ} (hab : a ≤ b) (hbm : b < m) (ha : 1 ≤ a) : rot m a b m = a - 1 := by
  unfold rot
  rw [if_neg (by omega), if_neg (by omega)]
  omega

theorem rot_last_zero {m b : ℕ} (hbm : b < m) : rot m 0 b m = b := by
  unfold rot
  rw [if_neg (by omega), if_pos (by omega)]
  omega

/-- Given arcs `v m → v a` and (when `1 ≤ a`) `v b → v 0`, the rotation is again a path. -/
theorem rotate {V : Type} (G : Digraph V) {m a b : ℕ} {f : ℕ → V} (hf : IsP G m f)
    (hab : a ≤ b) (hbm : b < m) (h1 : G.Adj (f m) (f a)) (h2 : 1 ≤ a → G.Adj (f b) (f 0)) :
    IsP G m (fun j => f (rot m a b j)) := by
  refine ⟨fun i j hi hj hij => ?_, fun j hj => ?_⟩
  · exact rot_inj hab hbm hi hj (hf.1 _ _ (rot_le hab hbm hi) (rot_le hab hbm hj) hij)
  · rcases rot_step hab hbm hj with ⟨e, lt⟩ | ⟨e1, e2⟩ | ⟨e1, e2, ha⟩
    · show G.Adj (f (rot m a b j)) (f (rot m a b (j + 1)))
      rw [e]
      exact hf.2 _ lt
    · show G.Adj (f (rot m a b j)) (f (rot m a b (j + 1)))
      rw [e1, e2]
      exact h1
    · show G.Adj (f (rot m a b j)) (f (rot m a b (j + 1)))
      rw [e1, e2]
      exact h2 ha

/-! ### Jackson's theorem -/

/-- No vertex starts one longest path on `S` and ends another: its in- and out-neighbours
would be disjoint subsets of `S` minus itself, which has fewer than `2k` elements. -/
theorem endpoint {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] {k m : ℕ}
    (hor : IsOriented G) (hout : ∀ x, k ≤ outdegree G x)
    (hin : ∀ x, k ≤ (Finset.univ.filter (fun y => G.Adj y x)).card)
    (hmax : ∀ g : ℕ → V, ¬ IsP G (m + 1) g) (hm : m + 1 ≤ 2 * k)
    (S : Finset V) (hSc : S.card ≤ m + 1) {g h : ℕ → V} (hg : IsP G m g) (hh : IsP G m h)
    (gS : ∀ i, i ≤ m → g i ∈ S) (hS : ∀ i, i ≤ m → h i ∈ S) (heq : g 0 = h m) : False := by
  classical
  have outs : Finset.univ.filter (fun w => G.Adj (g 0) w) ⊆ S.erase (g 0) := by
    intro w hw
    have hw' : G.Adj (g 0) w := (Finset.mem_filter.mp hw).2
    have hw'' : G.Adj (h m) w := heq ▸ hw'
    obtain ⟨i, hi, rfl⟩ := ext_end G hh hmax hw''
    refine Finset.mem_erase.mpr ⟨fun e => ?_, hS i hi⟩
    rw [e] at hw'
    exact hor _ _ hw' hw'
  have ins : Finset.univ.filter (fun w => G.Adj w (g 0)) ⊆ S.erase (g 0) := by
    intro w hw
    have hw' : G.Adj w (g 0) := (Finset.mem_filter.mp hw).2
    obtain ⟨i, hi, rfl⟩ := ext_start G hg hmax hw'
    refine Finset.mem_erase.mpr ⟨fun e => ?_, gS i hi⟩
    rw [e] at hw'
    exact hor _ _ hw' hw'
  have dis : Disjoint (Finset.univ.filter (fun w => G.Adj (g 0) w))
      (Finset.univ.filter (fun w => G.Adj w (g 0))) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hor _ _ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard := Finset.card_le_card (Finset.union_subset outs ins)
  rw [Finset.card_union_of_disjoint dis, Finset.card_erase_of_mem (gS 0 (Nat.zero_le _))] at hcard
  have h1 := hout (g 0)
  have h2 := hin (g 0)
  unfold outdegree at h1
  omega

/-- **Jackson's theorem** (1981), in the form used here: in an oriented graph with minimum in-
and out-degree `k ≥ 1`, a directed path that cannot be lengthened has at least `2k` arcs. -/
theorem jackson {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] {k m : ℕ}
    (hk : 1 ≤ k) (hor : IsOriented G) (hout : ∀ x, k ≤ outdegree G x)
    (hin : ∀ x, k ≤ (Finset.univ.filter (fun y => G.Adj y x)).card)
    {f : ℕ → V} (hf : IsP G m f) (hmax : ∀ g : ℕ → V, ¬ IsP G (m + 1) g) : 2 * k ≤ m := by
  classical
  by_contra hlt
  have hm : m + 1 ≤ 2 * k := by omega
  have noLoop : ∀ x, ¬ G.Adj x x := fun x hx => hor x x hx hx
  let S : Finset V := (Finset.range (m + 1)).image f
  have hSc : S.card ≤ m + 1 := Finset.card_image_le.trans (by simp)
  have memS : ∀ i, i ≤ m → f i ∈ S := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have rotS : ∀ a b, a ≤ b → b < m → ∀ i, i ≤ m → f (rot m a b i) ∈ S :=
    fun a b hab hbm i hi => memS _ (rot_le hab hbm hi)
  have endp : ∀ g h : ℕ → V, IsP G m g → IsP G m h → (∀ i, i ≤ m → g i ∈ S) →
      (∀ i, i ≤ m → h i ∈ S) → g 0 = h m → False :=
    fun g h hg hh gS hS heq => endpoint G hor hout hin hmax hm S hSc hg hh gS hS heq
  -- the out-neighbours of the last vertex and the in-neighbours of the first, by index
  let A := (Finset.range (m + 1)).filter (fun a => G.Adj (f m) (f a))
  let B := (Finset.range (m + 1)).filter (fun b => G.Adj (f b) (f 0))
  have memA : ∀ a, a ∈ A ↔ a ≤ m ∧ G.Adj (f m) (f a) := fun a => by
    simp only [A, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have memB : ∀ b, b ∈ B ↔ b ≤ m ∧ G.Adj (f b) (f 0) := fun b => by
    simp only [B, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hA : k ≤ A.card := by
    have sub : Finset.univ.filter (fun w => G.Adj (f m) w) ⊆ A.image f := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      obtain ⟨i, hi, rfl⟩ := ext_end G hf hmax hw'
      exact Finset.mem_image.mpr ⟨i, (memA i).mpr ⟨hi, hw'⟩, rfl⟩
    have h1 := (Finset.card_le_card sub).trans Finset.card_image_le
    have h2 := hout (f m)
    unfold outdegree at h2
    omega
  have hB : k ≤ B.card := by
    have sub : Finset.univ.filter (fun w => G.Adj w (f 0)) ⊆ B.image f := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      obtain ⟨i, hi, rfl⟩ := ext_start G hf hmax hw'
      exact Finset.mem_image.mpr ⟨i, (memB i).mpr ⟨hi, hw'⟩, rfl⟩
    have h1 := (Finset.card_le_card sub).trans Finset.card_image_le
    have h2 := hin (f 0)
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  -- arcs that the path and orientation rule out
  have A_ne_m : ∀ a, a ∈ A → a ≠ m := fun a ha e => by
    have := ((memA a).mp ha).2
    rw [e] at this
    exact noLoop _ this
  have hm1 : 1 ≤ m := by
    have := ((memA a0).mp ha0).1
    have := A_ne_m a0 ha0
    omega
  have A_ne_pred : ∀ a, a ∈ A → a + 1 ≠ m := fun a ha e => by
    have h1 := ((memA a).mp ha).2
    have h2 := hf.2 a (by omega)
    rw [e] at h2
    exact hor _ _ h2 h1
  have B_ne_0 : ∀ b, b ∈ B → b ≠ 0 := fun b hb e => by
    have := ((memB b).mp hb).2
    rw [e] at this
    exact noLoop _ this
  have B_ne_1 : ∀ b, b ∈ B → b ≠ 1 := fun b hb e => by
    have h1 := ((memB b).mp hb).2
    have h2 := hf.2 0 (by omega)
    rw [e] at h1
    exact hor _ _ h2 h1
  -- the last vertex does not dominate the first: rotate the cycle
  have no_m0 : ¬ G.Adj (f m) (f 0) := by
    intro h
    have hr := rotate G hf (le_refl 0) (by omega : 0 < m) h (fun h' => absurd h' (by omega))
    exact endp f _ hf hr memS (rotS 0 0 (le_refl 0) (by omega)) (by rw [rot_last_zero (by omega)])
  have A_ne_0 : ∀ a, a ∈ A → a ≠ 0 := fun a ha e => by
    have := ((memA a).mp ha).2
    rw [e] at this
    exact no_m0 this
  have B_ne_m : ∀ b, b ∈ B → b ≠ m := fun b hb e => by
    have := ((memB b).mp hb).2
    rw [e] at this
    exact no_m0 this
  -- the last vertex does not dominate the second
  have no_m1 : ¬ G.Adj (f m) (f 1) := by
    intro h
    have hb := (memB b0).mp hb0
    have b2 : 2 ≤ b0 := by have := B_ne_0 b0 hb0; have := B_ne_1 b0 hb0; omega
    have bm : b0 < m := by have := B_ne_m b0 hb0; omega
    have hr := rotate G hf (by omega : 1 ≤ b0) bm h (fun _ => hb.2)
    exact endp f _ hf hr memS (rotS 1 b0 (by omega) bm) (by rw [rot_last (by omega) bm (le_refl 1)])
  -- the second-to-last vertex does not dominate the first
  have no_p0 : ¬ G.Adj (f (m - 1)) (f 0) := by
    intro h
    have ha := (memA a0).mp ha0
    have a1 : 1 ≤ a0 := by have := A_ne_0 a0 ha0; omega
    have am : a0 ≤ m - 1 := by have := A_ne_m a0 ha0; omega
    have hr := rotate G hf am (by omega : m - 1 < m) ha.2 (fun _ => h)
    exact endp _ f hr hf (rotS a0 (m - 1) am (by omega)) memS
      (by show f (rot m a0 (m - 1) 0) = f m; rw [rot_zero (by omega)]; congr 1; omega)
  have A_range : ∀ a, a ∈ A → 2 ≤ a ∧ a + 2 ≤ m := fun a ha => by
    have h1 := (memA a).mp ha
    have := A_ne_m a ha
    have := A_ne_pred a ha
    have := A_ne_0 a ha
    have h1' : a ≠ 1 := fun e => by rw [e] at h1; exact no_m1 h1.2
    omega
  have B_range : ∀ b, b ∈ B → 2 ≤ b ∧ b + 2 ≤ m := fun b hb => by
    have h1 := (memB b).mp hb
    have := B_ne_0 b hb
    have := B_ne_1 b hb
    have := B_ne_m b hb
    have h1' : b + 1 ≠ m := fun e => by
      have e' : b = m - 1 := by omega
      rw [e'] at h1
      exact no_p0 h1.2
    omega
  -- the first out-neighbour index of the last vertex and the last in-neighbour index of the first
  have hAne : A.Nonempty := ⟨a0, ha0⟩
  have hBne : B.Nonempty := ⟨b0, hb0⟩
  set γ := A.min' hAne with hγdef
  set ξ := B.max' hBne with hξdef
  have hγ : γ ∈ A := Finset.min'_mem A hAne
  have hξ : ξ ∈ B := Finset.max'_mem B hBne
  have γle : ∀ a, a ∈ A → γ ≤ a := fun a ha => Finset.min'_le A a ha
  have leξ : ∀ b, b ∈ B → b ≤ ξ := fun b hb => Finset.le_max' B b hb
  have γr := A_range γ hγ
  have ξr := B_range ξ hξ
  -- counting
  have cA : A.card ≤ m - 2 + 1 - γ := by
    have : A ⊆ Finset.Icc γ (m - 2) := fun a ha => by
      have := A_range a ha
      have := γle a ha
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa using Finset.card_le_card this
  have cB : B.card ≤ ξ + 1 - 2 := by
    have : B ⊆ Finset.Icc 2 ξ := fun b hb => by
      have := B_range b hb
      have := leξ b hb
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa using Finset.card_le_card this
  let A₂ := A.filter (fun a => γ + 2 ≤ a ∧ a ≤ ξ)
  let B₂ := B.filter (fun b => γ ≤ b ∧ b + 2 ≤ ξ)
  have decA : A.card ≤ 2 + A₂.card + (m - 2 + 1 - (ξ + 1)) := by
    have h1 : (A.filter (fun a => a < γ + 2)).card ≤ 2 := by
      have : A.filter (fun a => a < γ + 2) ⊆ Finset.Icc γ (γ + 1) := fun a ha => by
        have h := Finset.mem_filter.mp ha
        have := γle a h.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h' := Finset.card_le_card this
      simp only [Nat.card_Icc] at h'
      omega
    have h3 : (A.filter (fun a => ξ < a)).card ≤ m - 2 + 1 - (ξ + 1) := by
      have : A.filter (fun a => ξ < a) ⊆ Finset.Icc (ξ + 1) (m - 2) := fun a ha => by
        have h := Finset.mem_filter.mp ha
        have := A_range a h.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simpa using Finset.card_le_card this
    have cover : A ⊆ (A.filter (fun a => a < γ + 2) ∪ A₂) ∪ A.filter (fun a => ξ < a) := by
      intro a ha
      simp only [A₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : a < γ + 2
      · exact Or.inl (Or.inl ⟨ha, h1⟩)
      · by_cases h2 : a ≤ ξ
        · exact Or.inl (Or.inr ⟨ha, by omega, h2⟩)
        · exact Or.inr ⟨ha, by omega⟩
    have c1 := Finset.card_le_card cover
    have c2 := Finset.card_union_le (A.filter (fun a => a < γ + 2) ∪ A₂) (A.filter (fun a => ξ < a))
    have c3 := Finset.card_union_le (A.filter (fun a => a < γ + 2)) A₂
    omega
  have decB : B.card ≤ (γ - 1 + 1 - 2) + B₂.card + 2 := by
    have h1 : (B.filter (fun b => b < γ)).card ≤ γ - 1 + 1 - 2 := by
      have : B.filter (fun b => b < γ) ⊆ Finset.Icc 2 (γ - 1) := fun b hb => by
        have h := Finset.mem_filter.mp hb
        have := B_range b h.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simpa using Finset.card_le_card this
    have h3 : (B.filter (fun b => ξ < b + 2)).card ≤ 2 := by
      have : B.filter (fun b => ξ < b + 2) ⊆ Finset.Icc (ξ - 1) ξ := fun b hb => by
        have h := Finset.mem_filter.mp hb
        have := leξ b h.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h' := Finset.card_le_card this
      simp only [Nat.card_Icc] at h'
      omega
    have cover : B ⊆ (B.filter (fun b => b < γ) ∪ B₂) ∪ B.filter (fun b => ξ < b + 2) := by
      intro b hb
      simp only [B₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : b < γ
      · exact Or.inl (Or.inl ⟨hb, h1⟩)
      · by_cases h2 : b + 2 ≤ ξ
        · exact Or.inl (Or.inr ⟨hb, by omega, h2⟩)
        · exact Or.inr ⟨hb, by omega⟩
    have c1 := Finset.card_le_card cover
    have c2 := Finset.card_union_le (B.filter (fun b => b < γ) ∪ B₂) (B.filter (fun b => ξ < b + 2))
    have c3 := Finset.card_union_le (B.filter (fun b => b < γ)) B₂
    omega
  -- an in-neighbour index `b` of the first vertex with `b + 2` an out-neighbour index of the last
  have pair : ∃ b, b ∈ B₂ ∧ b + 2 ∈ A₂ := by
    by_contra hno
    have dis : Disjoint A₂ (B₂.image (fun b => b + 2)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
      exact hno ⟨b, hb, hx⟩
    have sub : A₂ ∪ B₂.image (fun b => b + 2) ⊆ Finset.Icc (γ + 2) ξ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have h := Finset.mem_filter.mp hx
        exact Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        have h := Finset.mem_filter.mp hb
        exact Finset.mem_Icc.mpr ⟨by omega, h.2.2⟩
    have c := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (add_left_injective 2), Nat.card_Icc] at c
    omega
  obtain ⟨b, hbB₂, hbA₂⟩ := pair
  have hb := Finset.mem_filter.mp hbB₂
  have hx := Finset.mem_filter.mp hbA₂
  have hbB := (memB b).mp hb.1
  have hxA := (memA (b + 2)).mp hx.1
  have hγA := (memA γ).mp hγ
  have hξB := (memB ξ).mp hξ
  have bm : b < m := by have := B_range b hb.1; omega
  have ξm : ξ < m := by omega
  -- two rotations: `v (b+1)` starts one and ends the other
  have r1 := rotate G hf hb.2.1 bm hγA.2 (fun _ => hbB.2)
  have r2 := rotate G hf hb.2.2 ξm hxA.2 (fun _ => hξB.2)
  exact endp _ _ r1 r2 (rotS γ b hb.2.1 bm) (rotS (b + 2) ξ hb.2.2 ξm)
    (by
      show f (rot m γ b 0) = f (rot m (b + 2) ξ m)
      rw [rot_zero bm, rot_last hb.2.2 ξm (by omega)]
      congr 1)

/-- A longest path exists, and by Jackson's theorem it has at least `2k` arcs. -/
theorem path_2k {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hor : IsOriented G) (hout : ∀ x, k ≤ outdegree G x)
    (hin : ∀ x, k ≤ (Finset.univ.filter (fun y => G.Adj y x)).card) :
    HasDirectedPathOfLength G (2 * k) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have P0 : ∃ f : ℕ → V, IsP G 0 f := by
    refine ⟨fun _ => v, ?_⟩
    unfold IsP
    exact ⟨fun i j hi hj _ => by omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  let P : ℕ → Prop := fun n => ∃ f : ℕ → V, IsP G n f
  have hspec : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) P0
  obtain ⟨f, hf⟩ := hspec
  have hmax : ∀ g : ℕ → V, ¬ IsP G (Nat.findGreatest P (Fintype.card V) + 1) g := by
    intro g hg
    have hb := isP_bound G hg
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) ⟨g, hg⟩
  have h2k := jackson G hk hor hout hin hf hmax
  exact has_of_isP G (isP_mono G hf h2k)

end OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3_H1

open OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3_H1

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3.H1 := by
  intro V _ _ G _ k hk hor _ hout hin
  exact path_2k G (by omega) hor (fun x => (hout x).ge) (fun x => (hin x).ge)
