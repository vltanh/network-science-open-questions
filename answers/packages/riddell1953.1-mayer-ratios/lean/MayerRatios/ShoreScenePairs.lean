module

public import MayerRatios.ShoreDefs
public import MayerRatios.BarrierLapOrder

@[expose] public section

namespace MayerRatios.Shore.Process

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

open Barrier.Interval

lemma boltzmann_option {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {ι : Type} [Fintype ι] (Z : Option ι → Space d) :
    boltzmann f Z = (∏ i, (1 - f (Z none - Z (some i)))) * boltzmann f (Z ∘ later ι) := by
  rw [Canon.boltzmann_product, ← Region.pairs, pairs_decomp, prod_union (pairs_disjoint _),
    Region.pair_weight hf, prod_map, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  change 1 + Canon.pair f Z s(some i,none) = 1 - f (Z none - Z (some i))
  rw [Sym2.eq_swap, Canon.pair_eq hf, ← sub_eq_add_neg]

/-- Split off the bonds incident to the arriving particle. -/
lemma boltzmann_cons {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (x : Space d) {n : ℕ} (Y : Fin n → Space d) :
    boltzmann f (Fin.cons x Y : Fin (n+1) → Space d) =
      avail f ⟨n,Y⟩ x * boltzmann f Y := by
  let Z : Option (Fin n) → Space d := fun i => i.elim x Y
  have he : ∀ i : Fin (n+1), Z (finSuccEquiv n i) = (Fin.cons x Y : Fin (n+1) → Space d) i := by
    intro i
    cases i using Fin.cases <;> simp [Z]
  rw [← Canon.boltzmann_equiv (finSuccEquiv n) _ Z he hf, boltzmann_option hf]
  rfl

end
end MayerRatios.Shore.Process
