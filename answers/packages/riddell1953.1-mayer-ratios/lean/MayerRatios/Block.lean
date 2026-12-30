module

public import MayerRatios.BlockProducts

@[expose] public section

namespace MayerRatios.Test

open Finset Graft
open scoped Classical
noncomputable section

namespace Block

private lemma triple_sum {α β γ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (p : α → ℝ) (q : β → ℝ) (r : γ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, p a * q b * r c) =
      (∑ a ∈ A, p a) * (∑ b ∈ B, q b) * ∑ c ∈ C, r c := by
  rw [sum_mul_sum]
  simp_rw [sum_mul,mul_sum]

variable {d : ℕ} {ι : Type} [Fintype ι] {f : Space d → ℝ}

/-- Summing the nonempty sets of root bonds removes the empty product. -/
lemma contact_sum (f g : Space d → ℝ) (y : Option ι → Space d) :
    (∑ T ∈ (univ : Finset (Finset (Option ι))).filter Finset.Nonempty,
      ∏ a ∈ T, -(f (y a) * g (y a))) = -hit f g y := by
  have he : ((univ : Finset (Finset (Option ι))).filter Finset.Nonempty) = univ.erase ∅ := by
    ext T
    simp [ne_empty_iff_nonempty]
  have h := prod_one_add (f := fun a => -(f (y a) * g (y a))) (univ : Finset (Option ι))
  rw [powerset_univ] at h
  rw [he,sum_erase_eq_sub (mem_univ _),prod_empty,← h,hit]
  simp only [← sub_eq_add_neg]
  ring

lemma fiber_weight (s : Finset ι) (hf : Repulsive f) (g : Space d → ℝ)
    (x : Option ι → Space d) :
    (-1:ℝ)^Fintype.card (Option ι) *
      (∑ G ∈ (connectedGraphs (Option ι)).filter (fun J => piece J = s),
        ∏ e ∈ G.edgeFinset, edgeWeight f g x e) =
      block f g (first s x) * kernel f g (rest s x) := by
  rw [fiber_sum]
  simp_rw [assembled_product s hf g x]
  rw [triple_sum,contact_sum,block,kernel,connectedKernel,label_count s,pow_succ,pow_add]
  ring

end Block

/-- Component of the distinguished nonroot after deleting the root. -/
theorem decomposition {d : ℕ} {ι : Type} [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f)
    (g : Space d → ℝ) (x : Option ι → Space d) :
    kernel f g x = ∑ s : Finset ι, block f g (first s x) * kernel f g (rest s x) := by
  rw [kernel,← sum_fiberwise (connectedGraphs (Option ι)) Block.piece,mul_sum]
  exact sum_congr rfl fun s _ => Block.fiber_weight s hf g x

end
end MayerRatios.Test
