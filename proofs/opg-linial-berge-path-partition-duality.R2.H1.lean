import OMAReductions.R_opg_linial_berge_path_partition_duality_R2

/-!
# Step H1 of reduction R2 of the Linial-Berge path partition duality: Gallai-Milgram

Every finite loopless digraph has a partition into directed paths and an independent set with at
least as many vertices as there are paths (Gallai and Milgram, 1960).

Proof. A path partition of a vertex set `U` is stored as a finset `T` of terminals and a map
`path : V → List V`, each path written backwards (it starts at its terminal and each entry is
followed by an in-neighbour). Key lemma `step`, by strong induction on `|U|`: either `T` itself is
independent, or there is an arc `a → b` between two terminals. If the path of `b` is just `b`,
delete it and put `b` after `a`. Otherwise delete `b` from its path, whose new terminal is its
predecessor `v`, and apply the induction to `U - b`. If that gives an independent set we are done;
if it gives a partition with fewer paths whose terminals are old ones, put `b` back after `v` if
`v` is still a terminal, else after `a` if `a` still is, else as a one-vertex path (then two old
terminals were lost). Iterating from the partition into single vertices gives the theorem; at
the end the lists are converted into the indexed encoding of the statement.
-/
namespace OMA.GallaiMilgram

open OMA.S_opg_linial_berge_path_partition_duality

variable {V : Type}

/-- `(T, path)` partitions the vertex set `U` into directed paths. A path is stored backwards:
`path t` starts at its terminal `t`, and each entry is followed by an in-neighbour of it. -/
abbrev Good (D : Digraph V) (U T : Finset V) (path : V → List V) : Prop :=
  (∀ t ∈ T, ∃ r, path t = t :: r) ∧
  (∀ t ∈ T, (path t).IsChain (fun a b => D.Adj b a)) ∧
  (∀ t ∈ T, (path t).Nodup) ∧
  (∀ t ∈ T, ∀ s ∈ T, ∀ x, x ∈ path t → x ∈ path s → t = s) ∧
  (∀ x, x ∈ U ↔ ∃ t ∈ T, x ∈ path t)

theorem Good.mem_of_mem {D : Digraph V} {U T : Finset V} {path : V → List V}
    (h : Good D U T path) {t x : V} (ht : t ∈ T) (hx : x ∈ path t) : x ∈ U :=
  (h.2.2.2.2 x).2 ⟨t, ht, hx⟩

theorem Good.self_mem {D : Digraph V} {U T : Finset V} {path : V → List V}
    (h : Good D U T path) {t : V} (ht : t ∈ T) : t ∈ path t := by
  obtain ⟨r, hr⟩ := h.1 t ht
  rw [hr]
  exact List.mem_cons.2 (Or.inl rfl)

theorem Good.mem_U {D : Digraph V} {U T : Finset V} {path : V → List V}
    (h : Good D U T path) {t : V} (ht : t ∈ T) : t ∈ U :=
  h.mem_of_mem ht (h.self_mem ht)

/-- Put a new vertex `b` after the terminal `w` of one of the paths (needs the arc `w → b`). -/
theorem good_extend [DecidableEq V] {D : Digraph V} {U T : Finset V} {path : V → List V}
    (h : Good D U T path) {b w : V} (hb : b ∉ U) (hw : w ∈ T) (hwb : D.Adj w b) :
    Good D (insert b U) (insert b (T.erase w)) (Function.update path b (b :: path w)) := by
  have hbT : b ∉ T := fun hbT => hb (h.mem_U hbT)
  have hbp : ∀ t ∈ T, b ∉ path t := fun t ht hbt => hb (h.mem_of_mem ht hbt)
  have hne : ∀ t ∈ T, t ≠ b := fun t ht htb => hbT (htb ▸ ht)
  have hupd : ∀ t ∈ T, Function.update path b (b :: path w) t = path t :=
    fun t ht => Function.update_of_ne (hne t ht) _ _
  have hupdb : Function.update path b (b :: path w) b = b :: path w :=
    Function.update_self _ _ _
  have hmem : ∀ t, t ∈ insert b (T.erase w) ↔ t = b ∨ (t ≠ w ∧ t ∈ T) := by
    intro t
    simp only [Finset.mem_insert, Finset.mem_erase]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases (hmem t).1 ht with htb | ⟨_, htT⟩
    · rw [htb, hupdb]
      exact ⟨path w, rfl⟩
    · rw [hupd t htT]
      exact h1 t htT
  · intro t ht
    rcases (hmem t).1 ht with htb | ⟨_, htT⟩
    · rw [htb, hupdb]
      obtain ⟨r, hr⟩ := h1 w hw
      have hc := h2 w hw
      rw [hr] at hc ⊢
      exact List.isChain_cons_cons.2 ⟨hwb, hc⟩
    · rw [hupd t htT]
      exact h2 t htT
  · intro t ht
    rcases (hmem t).1 ht with htb | ⟨_, htT⟩
    · rw [htb, hupdb]
      exact List.nodup_cons.2 ⟨hbp w hw, h3 w hw⟩
    · rw [hupd t htT]
      exact h3 t htT
  · intro t ht s hs x hxt hxs
    rcases (hmem t).1 ht with htb | ⟨htw, htT⟩ <;>
      rcases (hmem s).1 hs with hsb | ⟨hsw, hsT⟩
    · rw [htb, hsb]
    · exfalso
      rw [htb, hupdb] at hxt
      rw [hupd s hsT] at hxs
      rcases List.mem_cons.1 hxt with hxb | hxw
      · exact hbp s hsT (hxb ▸ hxs)
      · exact hsw (h4 w hw s hsT x hxw hxs).symm
    · exfalso
      rw [hsb, hupdb] at hxs
      rw [hupd t htT] at hxt
      rcases List.mem_cons.1 hxs with hxb | hxw
      · exact hbp t htT (hxb ▸ hxt)
      · exact htw (h4 w hw t htT x hxw hxt).symm
    · rw [hupd t htT] at hxt
      rw [hupd s hsT] at hxs
      exact h4 t htT s hsT x hxt hxs
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_insert.1 hx with hxb | hxU
      · refine ⟨b, Finset.mem_insert_self _ _, ?_⟩
        rw [hupdb, hxb]
        exact List.mem_cons.2 (Or.inl rfl)
      · obtain ⟨t, ht, hxt⟩ := (h5 x).1 hxU
        by_cases htw : t = w
        · refine ⟨b, Finset.mem_insert_self _ _, ?_⟩
          rw [hupdb]
          rw [htw] at hxt
          exact List.mem_cons.2 (Or.inr hxt)
        · refine ⟨t, (hmem t).2 (Or.inr ⟨htw, ht⟩), ?_⟩
          rw [hupd t ht]
          exact hxt
    · rintro ⟨t, ht, hxt⟩
      rcases (hmem t).1 ht with htb | ⟨_, htT⟩
      · rw [htb, hupdb] at hxt
        rcases List.mem_cons.1 hxt with hxb | hxw
        · rw [hxb]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((h5 x).2 ⟨w, hw, hxw⟩)
      · rw [hupd t htT] at hxt
        exact Finset.mem_insert_of_mem ((h5 x).2 ⟨t, htT, hxt⟩)

/-- Add a new vertex `b` as a one-vertex path. -/
theorem good_single [DecidableEq V] {D : Digraph V} {U T : Finset V} {path : V → List V}
    (h : Good D U T path) {b : V} (hb : b ∉ U) :
    Good D (insert b U) (insert b T) (Function.update path b [b]) := by
  have hbT : b ∉ T := fun hbT => hb (h.mem_U hbT)
  have hbp : ∀ t ∈ T, b ∉ path t := fun t ht hbt => hb (h.mem_of_mem ht hbt)
  have hne : ∀ t ∈ T, t ≠ b := fun t ht htb => hbT (htb ▸ ht)
  have hupd : ∀ t ∈ T, Function.update path b [b] t = path t :=
    fun t ht => Function.update_of_ne (hne t ht) _ _
  have hupdb : Function.update path b [b] b = [b] := Function.update_self _ _ _
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.1 ht with htb | htT
    · rw [htb, hupdb]
      exact ⟨[], rfl⟩
    · rw [hupd t htT]
      exact h1 t htT
  · intro t ht
    rcases Finset.mem_insert.1 ht with htb | htT
    · rw [htb, hupdb]
      exact List.isChain_singleton _
    · rw [hupd t htT]
      exact h2 t htT
  · intro t ht
    rcases Finset.mem_insert.1 ht with htb | htT
    · rw [htb, hupdb]
      exact List.nodup_singleton _
    · rw [hupd t htT]
      exact h3 t htT
  · intro t ht s hs x hxt hxs
    rcases Finset.mem_insert.1 ht with htb | htT <;>
      rcases Finset.mem_insert.1 hs with hsb | hsT
    · rw [htb, hsb]
    · exfalso
      rw [htb, hupdb] at hxt
      rw [hupd s hsT] at hxs
      rw [List.mem_singleton.1 hxt] at hxs
      exact hbp s hsT hxs
    · exfalso
      rw [hsb, hupdb] at hxs
      rw [hupd t htT] at hxt
      rw [List.mem_singleton.1 hxs] at hxt
      exact hbp t htT hxt
    · rw [hupd t htT] at hxt
      rw [hupd s hsT] at hxs
      exact h4 t htT s hsT x hxt hxs
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_insert.1 hx with hxb | hxU
      · refine ⟨b, Finset.mem_insert_self _ _, ?_⟩
        rw [hupdb, hxb]
        exact List.mem_singleton.2 rfl
      · obtain ⟨t, ht, hxt⟩ := (h5 x).1 hxU
        refine ⟨t, Finset.mem_insert_of_mem ht, ?_⟩
        rw [hupd t ht]
        exact hxt
    · rintro ⟨t, ht, hxt⟩
      rcases Finset.mem_insert.1 ht with htb | htT
      · rw [htb, hupdb] at hxt
        rw [List.mem_singleton.1 hxt]
        exact Finset.mem_insert_self _ _
      · rw [hupd t htT] at hxt
        exact Finset.mem_insert_of_mem ((h5 x).2 ⟨t, htT, hxt⟩)

/-- Remove a one-vertex path `[b]`. -/
theorem good_remove_single [DecidableEq V] {D : Digraph V} {U T : Finset V}
    {path : V → List V} (h : Good D U T path) {b : V} (hbT : b ∈ T) (hpb : path b = [b]) :
    Good D (U.erase b) (T.erase b) path := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun t ht => h1 t (Finset.mem_of_mem_erase ht),
    fun t ht => h2 t (Finset.mem_of_mem_erase ht),
    fun t ht => h3 t (Finset.mem_of_mem_erase ht),
    fun t ht s hs => h4 t (Finset.mem_of_mem_erase ht) s (Finset.mem_of_mem_erase hs), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨hxb, hxU⟩ := Finset.mem_erase.1 hx
    obtain ⟨t, ht, hxt⟩ := (h5 x).1 hxU
    refine ⟨t, Finset.mem_erase.2 ⟨?_, ht⟩, hxt⟩
    intro htb
    rw [htb, hpb] at hxt
    exact hxb (List.mem_singleton.1 hxt)
  · rintro ⟨t, ht, hxt⟩
    obtain ⟨htb, htT⟩ := Finset.mem_erase.1 ht
    refine Finset.mem_erase.2 ⟨?_, (h5 x).2 ⟨t, htT, hxt⟩⟩
    intro hxb
    have hbb : b ∈ path b := by
      rw [hpb]
      exact List.mem_singleton.2 rfl
    rw [hxb] at hxt
    exact htb (h4 t htT b hbT b hxt hbb)

/-- Remove the terminal `b` of a path `b :: v :: r` with at least two vertices; `v` becomes the
new terminal of that path. -/
theorem good_remove_head [DecidableEq V] {D : Digraph V} {U T : Finset V} {path : V → List V}
    (h : Good D U T path) {b v : V} {r : List V} (hbT : b ∈ T) (hpb : path b = b :: v :: r) :
    v ∉ T ∧ Good D (U.erase b) (insert v (T.erase b)) (Function.update path v (v :: r)) := by
  have hself : ∀ t ∈ T, t ∈ path t := fun t ht => h.self_mem ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hnd : (b :: v :: r).Nodup := hpb ▸ h3 b hbT
  have hbnot : b ∉ v :: r := (List.nodup_cons.1 hnd).1
  have hbv : b ≠ v := by
    intro hbv
    apply hbnot
    rw [hbv]
    exact List.mem_cons.2 (Or.inl rfl)
  have hsub : ∀ x, x ∈ v :: r → x ∈ path b := by
    intro x hx
    rw [hpb]
    exact List.mem_cons.2 (Or.inr hx)
  have hvT : v ∉ T := by
    intro hvT
    exact hbv (h4 b hbT v hvT v (hsub v (List.mem_cons.2 (Or.inl rfl))) (hself v hvT))
  have hne : ∀ t ∈ T, t ≠ v := fun t ht htv => hvT (htv ▸ ht)
  have hupd : ∀ t ∈ T, Function.update path v (v :: r) t = path t :=
    fun t ht => Function.update_of_ne (hne t ht) _ _
  have hupdv : Function.update path v (v :: r) v = v :: r := Function.update_self _ _ _
  have hmem : ∀ t, t ∈ insert v (T.erase b) ↔ t = v ∨ (t ≠ b ∧ t ∈ T) := by
    intro t
    simp only [Finset.mem_insert, Finset.mem_erase]
  refine ⟨hvT, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases (hmem t).1 ht with htv | ⟨_, htT⟩
    · rw [htv, hupdv]
      exact ⟨r, rfl⟩
    · rw [hupd t htT]
      exact h1 t htT
  · intro t ht
    rcases (hmem t).1 ht with htv | ⟨_, htT⟩
    · rw [htv, hupdv]
      have hc := h2 b hbT
      rw [hpb] at hc
      exact (List.isChain_cons_cons.1 hc).2
    · rw [hupd t htT]
      exact h2 t htT
  · intro t ht
    rcases (hmem t).1 ht with htv | ⟨_, htT⟩
    · rw [htv, hupdv]
      exact (List.nodup_cons.1 hnd).2
    · rw [hupd t htT]
      exact h3 t htT
  · intro t ht s hs x hxt hxs
    rcases (hmem t).1 ht with htv | ⟨htb, htT⟩ <;>
      rcases (hmem s).1 hs with hsv | ⟨hsb, hsT⟩
    · rw [htv, hsv]
    · exfalso
      rw [htv, hupdv] at hxt
      rw [hupd s hsT] at hxs
      exact hsb (h4 b hbT s hsT x (hsub x hxt) hxs).symm
    · exfalso
      rw [hsv, hupdv] at hxs
      rw [hupd t htT] at hxt
      exact htb (h4 b hbT t htT x (hsub x hxs) hxt).symm
    · rw [hupd t htT] at hxt
      rw [hupd s hsT] at hxs
      exact h4 t htT s hsT x hxt hxs
  · intro x
    constructor
    · intro hx
      obtain ⟨hxb, hxU⟩ := Finset.mem_erase.1 hx
      obtain ⟨t, ht, hxt⟩ := (h5 x).1 hxU
      by_cases htb : t = b
      · refine ⟨v, Finset.mem_insert_self _ _, ?_⟩
        rw [hupdv]
        rw [htb, hpb] at hxt
        rcases List.mem_cons.1 hxt with h' | h'
        · exact absurd h' hxb
        · exact h'
      · refine ⟨t, (hmem t).2 (Or.inr ⟨htb, ht⟩), ?_⟩
        rw [hupd t ht]
        exact hxt
    · rintro ⟨t, ht, hxt⟩
      rcases (hmem t).1 ht with htv | ⟨htb, htT⟩
      · rw [htv, hupdv] at hxt
        refine Finset.mem_erase.2 ⟨?_, (h5 x).2 ⟨b, hbT, hsub x hxt⟩⟩
        intro hxb
        rw [hxb] at hxt
        exact hbnot hxt
      · rw [hupd t htT] at hxt
        refine Finset.mem_erase.2 ⟨?_, (h5 x).2 ⟨t, htT, hxt⟩⟩
        intro hxb
        rw [hxb] at hxt
        exact htb (h4 t htT b hbT b hxt (hself b hbT))

/-- The key lemma of Gallai and Milgram: a path partition of `U` either has an independent set
with at least as many vertices as it has paths, or can be replaced by a partition of `U` with
fewer paths whose terminals are among the old ones. -/
theorem step [DecidableEq V] (D : Digraph V) (hl : ∀ v, ¬ D.Adj v v) (n : ℕ) :
    ∀ (U : Finset V), U.card = n → ∀ (T : Finset V) (path : V → List V), Good D U T path →
      (∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ D.Adj a b) ∧ T.card ≤ I.card) ∨
      (∃ (T' : Finset V) (path' : V → List V),
        Good D U T' path' ∧ T' ⊆ T ∧ T'.card < T.card) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU T path hG
  by_cases hind : ∀ a ∈ T, ∀ b ∈ T, ¬ D.Adj a b
  · exact Or.inl ⟨T, hind, le_rfl⟩
  push Not at hind
  obtain ⟨a, ha, b, hb, hab⟩ := hind
  have hab' : a ≠ b := by
    intro h
    rw [h] at hab
    exact hl b hab
  have hbU : b ∈ U := hG.mem_U hb
  have haTb : a ∈ T.erase b := Finset.mem_erase.2 ⟨hab', ha⟩
  have hcardT : (T.erase b).card + 1 = T.card := Finset.card_erase_add_one hb
  have hcardTa : ((T.erase b).erase a).card + 1 = (T.erase b).card :=
    Finset.card_erase_add_one haTb
  have hbnot : b ∉ U.erase b := Finset.notMem_erase b U
  obtain ⟨r, hr⟩ := hG.1 b hb
  cases r with
  | nil =>
    right
    have hG1 := good_remove_single hG hb hr
    have hG2 := good_extend hG1 hbnot haTb hab
    rw [Finset.insert_erase hbU] at hG2
    refine ⟨_, _, hG2, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with hxb | hx'
      · rw [hxb]
        exact hb
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx')
    · have h1 := Finset.card_insert_le b ((T.erase b).erase a)
      omega
  | cons v r =>
    obtain ⟨hvT, hG1⟩ := good_remove_head hG hb hr
    have hvTb : v ∉ T.erase b := fun h => hvT (Finset.mem_of_mem_erase h)
    have hcardT1 : (insert v (T.erase b)).card = T.card := by
      rw [Finset.card_insert_of_notMem hvTb]
      omega
    have hUlt : (U.erase b).card < n := by
      rw [← hU]
      exact Finset.card_erase_lt_of_mem hbU
    have hvb : D.Adj v b := by
      have hc := hG.2.1 b hb
      rw [hr] at hc
      exact (List.isChain_cons_cons.1 hc).1
    rcases ih _ hUlt (U.erase b) rfl _ _ hG1 with ⟨I, hI, hIc⟩ | ⟨T', p', hG', hsub, hlt⟩
    · left
      exact ⟨I, hI, by omega⟩
    · right
      have hsubT : ∀ x ∈ T', x ≠ v → x ∈ T := by
        intro x hx hxv
        rcases Finset.mem_insert.1 (hsub hx) with h' | h'
        · exact absurd h' hxv
        · exact Finset.mem_of_mem_erase h'
      by_cases hvT' : v ∈ T'
      · have hG2 := good_extend hG' hbnot hvT' hvb
        rw [Finset.insert_erase hbU] at hG2
        refine ⟨_, _, hG2, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with hxb | hx'
          · rw [hxb]
            exact hb
          · obtain ⟨hxv, hxT'⟩ := Finset.mem_erase.1 hx'
            exact hsubT x hxT' hxv
        · have h1 := Finset.card_insert_le b (T'.erase v)
          have h2 := Finset.card_erase_add_one hvT'
          omega
      · by_cases haT' : a ∈ T'
        · have hG2 := good_extend hG' hbnot haT' hab
          rw [Finset.insert_erase hbU] at hG2
          refine ⟨_, _, hG2, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with hxb | hx'
            · rw [hxb]
              exact hb
            · obtain ⟨_, hxT'⟩ := Finset.mem_erase.1 hx'
              exact hsubT x hxT' (fun h => hvT' (h ▸ hxT'))
          · have h1 := Finset.card_insert_le b (T'.erase a)
            have h2 := Finset.card_erase_add_one haT'
            omega
        · have hG2 := good_single hG' hbnot
          rw [Finset.insert_erase hbU] at hG2
          refine ⟨_, _, hG2, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with hxb | hxT'
            · rw [hxb]
              exact hb
            · exact hsubT x hxT' (fun h => hvT' (h ▸ hxT'))
          · have hsub2 : T' ⊆ (T.erase b).erase a := by
              intro x hxT'
              have hxv : x ≠ v := fun h => hvT' (h ▸ hxT')
              have hxa : x ≠ a := fun h => haT' (h ▸ hxT')
              have hxT := hsubT x hxT' hxv
              have hxb : x ≠ b := by
                intro h
                rcases Finset.mem_insert.1 (hsub hxT') with h' | h'
                · exact hxv h'
                · exact (Finset.mem_erase.1 h').1 h
              exact Finset.mem_erase.2 ⟨hxa, Finset.mem_erase.2 ⟨hxb, hxT⟩⟩
            have h1 := Finset.card_insert_le b T'
            have h2 := Finset.card_le_card hsub2
            omega

theorem good_singletons [DecidableEq V] [Fintype V] (D : Digraph V) :
    Good D Finset.univ Finset.univ (fun v => [v]) := by
  refine ⟨fun t _ => ⟨[], rfl⟩, fun t _ => List.isChain_singleton t,
    fun t _ => List.nodup_singleton t, ?_, ?_⟩
  · intro t _ s _ x hxt hxs
    rw [List.mem_singleton] at hxt hxs
    rw [← hxt, ← hxs]
  · intro x
    simp

theorem exists_good [DecidableEq V] [Fintype V] (D : Digraph V) (hl : ∀ v, ¬ D.Adj v v) :
    ∃ (T : Finset V) (path : V → List V), Good D Finset.univ T path ∧
      ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ D.Adj a b) ∧ T.card ≤ I.card := by
  have key : ∀ m (T : Finset V) (path : V → List V), T.card = m →
      Good D Finset.univ T path →
      ∃ (T : Finset V) (path : V → List V), Good D Finset.univ T path ∧
        ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ D.Adj a b) ∧ T.card ≤ I.card := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro T path hm hG
    rcases step D hl _ Finset.univ rfl T path hG with ⟨I, hI, hc⟩ | ⟨T', p', hG', _, hlt⟩
    · exact ⟨T, path, hG, I, hI, hc⟩
    · exact ih _ (by omega) T' p' rfl hG'
  exact key _ Finset.univ (fun v => [v]) rfl (good_singletons D)

theorem sigma_eq_of {N : ℕ} {f : Fin N → ℕ} (a b : Σ j, Fin (f j + 1))
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  obtain ⟨j, i⟩ := a
  obtain ⟨j', i'⟩ := b
  simp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

/-- **Gallai–Milgram theorem**: every finite loopless digraph has a partition into directed
paths and an independent set with at least as many vertices as there are paths. -/
theorem gallai_milgram (V : Type) [Fintype V] (D : Digraph V) (hl : ∀ v, ¬ D.Adj v v) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ N ≤ S.card := by
  classical
  obtain ⟨T, path, hG, I, hI, hc⟩ := exists_good D hl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  let e := T.equivFin
  let t : Fin T.card → V := fun j => (e.symm j : V)
  have ht : ∀ j, t j ∈ T := fun j => (e.symm j).2
  let L : Fin T.card → List V := fun j => (path (t j)).reverse
  have hLpos : ∀ j, 0 < (L j).length := by
    intro j
    obtain ⟨r, hr⟩ := h1 (t j) (ht j)
    simp [L, hr]
  have hLnd : ∀ j, (L j).Nodup := fun j => List.nodup_reverse.2 (h3 _ (ht j))
  have hLch : ∀ j, (L j).IsChain D.Adj := fun j => List.isChain_reverse.2 (h2 _ (ht j))
  have hLmem : ∀ j x, x ∈ L j ↔ x ∈ path (t j) := fun j x => List.mem_reverse
  let len : Fin T.card → ℕ := fun j => (L j).length - 1
  have hlen : ∀ j, len j + 1 = (L j).length := by
    intro j
    have := hLpos j
    simp only [len]
    omega
  let p : ∀ j, Fin (len j + 1) → V := fun j i => (L j).getD i.1 (t j)
  have hp : ∀ j (i : Fin (len j + 1)),
      p j i = (L j)[i.1]'(lt_of_lt_of_eq i.2 (hlen j)) := by
    intro j i
    exact List.getD_eq_getElem _ _ (lt_of_lt_of_eq i.2 (hlen j))
  refine ⟨T.card, len, p, ?_, ?_, I, hI, hc⟩
  · intro j
    refine And.intro ?_ ?_
    · intro i i' hii'
      rw [hp, hp] at hii'
      exact Fin.ext ((hLnd j).getElem_inj_iff.1 hii')
    · intro i
      rw [hp, hp]
      have hi : i.1 + 1 < (L j).length := by
        have := hlen j
        have := i.2
        omega
      exact List.isChain_iff_getElem.1 (hLch j) i.1 hi
  · intro x
    obtain ⟨s, hs, hxs⟩ := (h5 x).1 (Finset.mem_univ x)
    have htj : t (e ⟨s, hs⟩) = s := by simp [t]
    have hxL : x ∈ L (e ⟨s, hs⟩) := (hLmem _ x).2 (by rw [htj]; exact hxs)
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 hxL
    have hi' : i < len (e ⟨s, hs⟩) + 1 := by
      have := hlen (e ⟨s, hs⟩)
      omega
    refine ExistsUnique.intro ⟨e ⟨s, hs⟩, ⟨i, hi'⟩⟩ ?_ ?_
    · show p (e ⟨s, hs⟩) ⟨i, hi'⟩ = x
      rw [hp]
      exact hxi
    · rintro ⟨j', i'⟩ hy
      have hy' : p j' i' = x := hy
      rw [hp] at hy'
      have hxj' : x ∈ L j' := List.mem_iff_getElem.2 ⟨i'.1, _, hy'⟩
      have hjj : j' = e ⟨s, hs⟩ := by
        have h := h4 (t j') (ht j') (t (e ⟨s, hs⟩)) (ht _) x ((hLmem j' x).1 hxj')
          ((hLmem _ x).1 hxL)
        have h' : e.symm j' = e.symm (e ⟨s, hs⟩) := Subtype.ext h
        exact e.symm.injective h'
      have hii : i'.1 = i := by
        subst hjj
        exact (hLnd _).getElem_inj_iff.1 (hy'.trans hxi.symm)
      exact sigma_eq_of _ _ hjj hii

end OMA.GallaiMilgram

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R2.H1 := by
  intro V _ D hl
  exact OMA.GallaiMilgram.gallai_milgram V D hl