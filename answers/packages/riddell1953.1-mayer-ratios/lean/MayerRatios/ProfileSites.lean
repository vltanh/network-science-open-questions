module

public import MayerRatios.ProfileDefs
public import MayerRatios.Intensity

@[expose] public section

namespace MayerRatios.Profile

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f g : Space d → ℝ}

/-- Self-conflicts impose the site restriction and all other conflicts are unchanged. -/
def choice (t : Tree ι) (f g : Space d → ℝ) (z : ι → Tree.Draw d) (i j : ι) :=
  t.pair f z i j * if i = j then checkSites t g z i else 1

lemma choice_range (t : Tree ι) (hf : Repulsive f) (hg : Gate g)
    (z : ι → Tree.Draw d) (i j : ι) :
    0 ≤ choice t f g z i j ∧ choice t f g z i j ≤ 1 := by
  apply Tree.unit_mul (t.pair_range hf z i j)
  split
  · exact ⟨hg.nonneg _,hg.le_one _⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma choice_meas (t : Tree ι) (hf : Repulsive f) (hg : Gate g) (i j : ι) :
    Measurable (fun z => choice t f g z i j) := by
  refine (t.pair_meas hf i j).mul ?_
  by_cases h : i = j
  · simp only [h,↓reduceIte]
    exact hg.meas.comp (t.point_meas (some j))
  simp [h]

variable [Fintype ι]

lemma total_choice (t : Tree ι) (f g : Space d → ℝ) (z : ι → Tree.Draw d) :
    (∏ i, ∏ j, choice t f g z i j) = weight t f g z := by
  simp only [choice,prod_mul_distrib,weight,Tree.weight]
  simp

lemma amount_le (hf : Repulsive f) (hg : Gate g) (t : Tree ι) :
    0 ≤ amount t f g ∧ amount t f g ≤ t.integralWeight f := by
  have hn (z : ι → Tree.Draw d) : 0 ≤ weight t f g z :=
    mul_nonneg (t.weight_range hf z).1 (prod_nonneg fun _ _ => hg.nonneg _)
  have hu (z : ι → Tree.Draw d) : weight t f g z ≤ t.weight f z :=
    mul_le_of_le_one_right (t.weight_range hf z).1
      (prod_le_one₀ (fun _ _ => hg.nonneg _) (fun _ _ => hg.le_one _))
  have hm : Measurable (weight t f g) := (t.weight_meas hf).mul
    (Finset.measurable_prod _ fun i _ => hg.meas.comp (t.point_meas (some i)))
  refine ⟨integral_nonneg hn,integral_mono ?_ (t.weight_int hf) hu⟩
  exact (t.weight_int hf).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall hn) (Eventually.of_forall hu)

lemma coefficient_le (hf : Repulsive f) (hg : Gate g) (n : ℕ) :
    coefficient f g n ≤ rooted f n := by
  rw [coefficient,rooted,tsum_fintype]
  exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => (amount_le hf hg t).2)
    (Nat.cast_nonneg _)

lemma coefficient_one (f : Space d → ℝ) : coefficient f (fun _ => 1) = rooted f := by
  funext n
  simp [coefficient,rooted,tsum_fintype,amount,weight,checkSites,Tree.integralWeight]

end
end MayerRatios.Profile
