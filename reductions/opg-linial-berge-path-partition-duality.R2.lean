import OMAStatements.S_opg_linial_berge_path_partition_duality

/-!
# Linial-Berge path partition duality, split by `k`

The statement asks, for every finite loopless digraph `D` and every `k ≥ 1`, for a path partition
of `D` and an induced `k`-colourable vertex set `S` whose size is at least the `k`-norm
`∑ min (|P|, k)` of the partition. This reduction splits by the value of `k`:

* `H1` is the case `k = 1` in its classical form, the theorem of Gallai and Milgram (1960): there
  is a path partition into `N` paths and an independent set with at least `N` vertices. (An
  independent set is the same as an induced `1`-colourable set, and the `1`-norm of a partition is
  its number of paths.)
* `H2` is the case `k = 2`, proved by Berger and Hartman (2008), who settled Berge's strong path
  partition conjecture for `k = 2`.
* `H3` is the case `k ≥ 3`, which is open.
-/

namespace OMA.R_opg_linial_berge_path_partition_duality_R2

open OMA.S_opg_linial_berge_path_partition_duality

/-- Gallai-Milgram: a path partition into `N` paths together with an independent set of size at
least `N`. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ N ≤ S.card

/-- The case `k = 2` (Berger and Hartman). -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin 2), IsProperOn D S c ∧
        ∑ j, min (len j + 1) 2 ≤ S.card

/-- The open cases `k ≥ 3`. -/
def H3 : Prop := ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    ∀ k : ℕ, 3 ≤ k →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_linial_berge_path_partition_duality.main := by
  intro h1 h2 h3 V _ D hl k hk
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · obtain ⟨N, len, p, hp, hu, S, hS, hN⟩ := h1 V D hl
      refine ⟨N, len, p, hp, hu, S, fun _ => 0, ?_, ?_⟩
      · intro u hu v hv huv
        exact absurd huv (hS u hu v hv)
      · have hone : ∀ j : Fin N, min (len j + 1) 1 = 1 := fun j => by omega
        calc ∑ j, min (len j + 1) 1 = ∑ _j : Fin N, 1 :=
              Finset.sum_congr rfl (fun j _ => hone j)
          _ = N := by simp
          _ ≤ S.card := hN
    · exact h2 V D hl
  · exact h3 V D hl k hk3

end OMA.R_opg_linial_berge_path_partition_duality_R2
