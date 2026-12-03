import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1
import Mathlib

/-!
# Averaging identity for Eulerian automata

Kari (2003) proved the Černý bound for Eulerian automata; this is a known result. This file
proves the averaging identity of the argument as presented by Steinberg (The averaging trick
and the Černý conjecture, 2010).

Suppose every state of `M` has exactly `|α|` incoming transitions. For a set `T` of states,
count the pairs `(q, a)` with `q a ∈ T` by their target: each `t ∈ T` receives `|α|` of them,
so the letters together send `|α| |T|` states into `T` (`sum_letters`).

For words, split a word of length `m + 1` into its first letter `a` and the rest `u`. Then
`q (a u) ∈ S` exactly when `q a ∈ S u⁻¹`, so summing over `a` first gives `|α| |S u⁻¹|` for
each `u`, and summing over `u` uses the induction hypothesis:
`∑_{|w| = m + 1} |S w⁻¹| = |α| ∑_{|u| = m} |S u⁻¹| = |α| |α|^m |S|`.
-/

namespace OMA.CernyAveraging

/-- If every state has in-degree `|α|`, the letters together send exactly `|α| |T|` states
into any set of states `T`. -/
theorem sum_letters {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (h : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (T : Set σ) :
    ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T := by
  classical
  have fiber (t : σ) :
      (Finset.univ.filter (fun p : σ × α => M.step p.1 p.2 = t)).card = Fintype.card α := by
    rw [← h t, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc ∑ a : α, Nat.card {q : σ // M.step q a ∈ T}
      = ∑ a : α, ∑ q : σ, (if M.step q a ∈ T then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    _ = ∑ p : σ × α, (if M.step p.1 p.2 ∈ T then 1 else 0) :=
        (Fintype.sum_prod_type_right (fun p : σ × α => if M.step p.1 p.2 ∈ T then 1 else 0)).symm
    _ = (Finset.univ.filter (fun p : σ × α => M.step p.1 p.2 ∈ T)).card :=
        (Finset.card_filter _ _).symm
    _ = ∑ t ∈ Finset.univ.filter (fun t : σ => t ∈ T),
          ((Finset.univ.filter (fun p : σ × α => M.step p.1 p.2 ∈ T)).filter
            (fun p => M.step p.1 p.2 = t)).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun p : σ × α => M.step p.1 p.2)
          (fun p hp => Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩))
    _ = ∑ t ∈ Finset.univ.filter (fun t : σ => t ∈ T), Fintype.card α := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← fiber t, Finset.filter_filter]
        refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
        have htT : t ∈ T := (Finset.mem_filter.mp ht).2
        constructor
        · exact fun hp => hp.2
        · intro hp
          refine ⟨?_, hp⟩
          rw [hp]
          exact htT
    _ = Fintype.card α * Nat.card T := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Nat.card_eq_fintype_card,
          Fintype.card_subtype]

/-- The averaging identity: summing `|S w⁻¹|` over the `|α|^m` words `w` of length `m` gives
`|α|^m |S|`, when every state has in-degree `|α|`. -/
theorem averaging {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (h : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) :
    ∀ (m : ℕ) (S : Set σ),
      ∑ v : Fin m → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
        Fintype.card α ^ m * Nat.card S := by
  intro m
  induction m with
  | zero =>
    intro S
    rw [Fintype.sum_unique, List.ofFn_zero, pow_zero, Nat.one_mul]
    rfl
  | succ m ih =>
    intro S
    calc ∑ v : Fin (m + 1) → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S}
        = ∑ p : α × (Fin m → α),
            Nat.card {q : σ // M.evalFrom q (List.ofFn (Fin.cons p.1 p.2 : Fin (m + 1) → α)) ∈ S} :=
          (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm
      _ = ∑ a : α, ∑ u : Fin m → α,
            Nat.card {q : σ // M.step q a ∈ {r : σ | M.evalFrom r (List.ofFn u) ∈ S}} := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
          simp only [List.ofFn_cons, DFA.evalFrom_cons, Set.mem_ofPred_eq]
      _ = ∑ u : Fin m → α, ∑ a : α,
            Nat.card {q : σ // M.step q a ∈ {r : σ | M.evalFrom r (List.ofFn u) ∈ S}} :=
          Finset.sum_comm
      _ = ∑ u : Fin m → α,
            Fintype.card α * Nat.card {r : σ // M.evalFrom r (List.ofFn u) ∈ S} :=
          Finset.sum_congr rfl fun u _ => sum_letters M h _
      _ = Fintype.card α * (Fintype.card α ^ m * Nat.card S) := by
          rw [← Finset.mul_sum, ih S]
      _ = Fintype.card α ^ (m + 1) * Nat.card S := by
          rw [pow_succ, Nat.mul_comm (Fintype.card α ^ m) (Fintype.card α), Nat.mul_assoc]

end OMA.CernyAveraging

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro α σ _ _ M h m S
  exact OMA.CernyAveraging.averaging M h m S
