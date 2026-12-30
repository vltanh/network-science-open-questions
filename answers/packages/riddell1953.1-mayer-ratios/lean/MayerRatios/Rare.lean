module

public import MayerRatios.RareRate

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

theorem rootUpper {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    rooted f n ≤ Real.exp (n+1:ℝ) := Rare.total_upper hf (Fintype.card_fin n)

theorem fewLeaves :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ d : ℕ, ∀ f : Space d → ℝ, Repulsive f →
      9/8 ≤ rooted f 2 → rooted f 0 = 1 → rooted f 1 = 1 →
      (∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) →
      ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι →
      let n : ℝ := Fintype.card ι
      n * (∑ t : Tree ι, if (#t.leaves:ℝ) < c*n then t.integralWeight f else 0) ≤
        ∑ t : Tree ι, t.integralWeight f := by
  refine ⟨1/400,by norm_num,20000,?_⟩
  intro d f hf h₂ h₀ h₁ hjoin ι _ hn n
  rw [Tree.sum_integral hf]
  exact (Rare.rare_bound (ι := ι) hf rfl hn).trans (mul_le_mul_of_nonneg_left
    (Rare.base_power h₂ h₀ h₁ hjoin _) (Nat.cast_nonneg _))

end
end MayerRatios
