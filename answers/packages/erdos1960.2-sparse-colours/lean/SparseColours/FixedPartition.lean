module

public import SparseColours.FixedPartitionWitness
public import SparseColours.FixedResult

/-! The fully labelled words of minimum excess in the clique cases. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

/-- A minimum-excess witness using every label is exactly a word of
clique edges for a partition into blocks of size q+1. -/
theorem witness_blocks (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u)
    (hcase : q = 3 ∨ u = 1) (k : ℕ) (ω : Fresh (Fin k) (k+leastExcess q u)) :
    witness q u k (edgeBag ω) ↔
      ∃ F ∈ blocks (Fin k) (q+1) u, keys ω = blockEdges F := by
  constructor
  · intro hw
    have hv : vertices (edgeBag ω) = univ :=
      eq_univ_of_card _ (hw.1.trans (Fintype.card_fin k).symm)
    have hc : core q (edgeBag ω) = univ := by
      refine eq_univ_of_forall fun v => witness_core le_rfl hw ?_
      rw [hv]
      exact mem_univ v
    have he : coreExcess q (edgeBag ω) = leastExcess q u := by
      rw [coreExcess,hc,Surplus.inside_all]
      simp [edgeBag]
    have h := core_law.classify q hq u hu hcase _ (Partition.simple ω) hw.2.2 he
    rw [hc] at h
    exact Partition.keys_of_cliques ω h
  · rintro ⟨F,hf,he⟩
    simpa only [Fintype.card_fin] using Partition.witness_of_blocks hf he.symm.le

end SparseColours.Fixed
