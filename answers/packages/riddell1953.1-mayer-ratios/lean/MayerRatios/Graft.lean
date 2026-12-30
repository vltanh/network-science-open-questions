module

public import MayerRatios.GraftJoin
public import MayerRatios.GraftBalanced

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

variable [Fintype ι] {n : ℕ}

def assemble (c : Cuts ι n) : Tree ι :=
  glue c.2.1.1.val c.2.1.2.1 c.2.1.2.2 c.2.2

lemma assemble_surjective (hn : Fintype.card ι = n) (hn' : 2 ≤ n) :
    Function.Surjective (assemble (ι := ι) (n := n)) := by
  intro t
  obtain ⟨v,U,h,hk⟩ := balanced t n hn hn'
  let W : Labels ι U.card := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  exact ⟨⟨⟨U.card,hk⟩,⟨W,h.branch,h.trunk⟩,outside U v⟩,h.restore⟩

lemma assemble_bound (hf : Repulsive f) (c : Cuts ι n) :
    (assemble c).integralWeight f ≤ amount f c.2.1 := by
  rw [←cost_amount hf]
  exact integral_mono ((assemble c).weight_int hf) (cost_int hf c.2.1)
    (weight_le _ _ _ _ hf)

lemma cut_estimate (hf : Repulsive f) (hn : Fintype.card ι = n) (hn' : 2 ≤ n) :
    rooted f n ≤ ∑ k ∈ splitSizes n, ((n:ℝ)-k+1) * rooted f k * rooted f (n-k) := by
  obtain ⟨g,hg⟩ := (assemble_surjective hn hn').hasRightInverse
  have h := inject_sum g hg.injective (fun t => t.integralWeight f) (fun c => amount f c.2.1)
    (fun c => amount_nonneg hf _) fun t => by
      have hx := assemble_bound hf (g t)
      rwa [hg t] at hx
  rw [Tree.sum_integral hf,hn,cuts_total hf hn] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end MayerRatios.Graft

namespace MayerRatios

open Finset

/-- Concatenation and a balanced cut for the rooted continuum integral. -/
theorem treeBounds {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) ∧
    (∀ n : ℕ, 2 ≤ n →
      rooted f n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * rooted f i * rooted f (n-i)) := by
  constructor
  · intro i j
    simpa only [Nat.add_sub_cancel_left] using Graft.join_estimate hf
      (Fintype.card_fin (i+j)) (Nat.le_add_right i j)
  · exact fun n hn => Graft.cut_estimate hf (Fintype.card_fin n) hn

end MayerRatios
