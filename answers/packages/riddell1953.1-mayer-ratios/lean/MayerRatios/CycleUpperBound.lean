module

public import MayerRatios.CycleUpperStep

@[expose] public section

namespace MayerRatios.Variation.LastStep

open Filter Topology Finset MeasureTheory Test Away Away.Weighted
open scoped Classical
noncomputable section

variable {d k : ℕ} {F h : Space d → ℝ} {D : ℝ}

def costSum (F h : Space d → ℝ) (x : Fin k → Space d) :=
  ∑ t : Tree (Fin k), ∑ j, marked F h t j (t.increments x)

private lemma same_mass (hF : Repulsive F) (hh : Repulsive h) (t : Tree (Fin k)) (j : Fin k) :
    (∫ x, marked F h t j (t.increments x)) = ∫ y, marked F h t j y := by
  have he := incrementsPreserve t d
  have hm := (marked_int hF hh t j).aestronglyMeasurable
  rw [← integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact hm),he.map_eq]

lemma cost_estimate (hF : Repulsive F) (hh : Repulsive h)
    (hD : ∀ v, (∫ u, F u * overlap F h (u + v)) ≤ D) (k : ℕ) :
    Integrable (costSum (k := k) F h) volume ∧
    (∫ x : Fin k → Space d, costSum F h x) ≤
      Nat.card (Tree (Fin k)) * (k : ℝ) * (mass F)^(k-1) * D := by
  have hi (t : Tree (Fin k)) (j : Fin k) :
      Integrable (fun x => marked F h t j (t.increments x)) volume :=
    (incrementsPreserve t d).integrable_comp_of_integrable (marked_int hF hh t j)
  have hs (t : Tree (Fin k)) := integrable_finsetSum univ (fun j _ => hi t j)
  refine ⟨integrable_finsetSum univ (fun t _ => hs t),?_⟩
  unfold costSum
  rw [integral_finsetSum _ (fun t _ => hs t)]
  calc
    _ ≤ ∑ _t : Tree (Fin k), ∑ _j : Fin k, (mass F)^(k-1)*D := by
      refine sum_le_sum fun t _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi t j)]
      exact sum_le_sum fun j _ => (same_mass hF hh t j).trans_le (cost hF hh hD t j)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.card_eq_fintype_card]
      ring

lemma kernel_bound (hF : Repulsive F) (x : Fin k → Space d) :
    kernel F (fun _ => 1) x ≤ ∑ t : Tree (Fin k), ∏ i, F (t.increments x i) := by
  have := prioritiesProbability (Fin k)
  obtain ⟨p,hp⟩ := (prioritiesInjective (Fin k)).exists
  rw [identity hF _ p hp]
  exact sum_le_sum fun t _ => mul_le_of_le_one_right
    (prod_nonneg fun _ _ => hF.nonneg _) (bounded t hF unit_gate _).2

lemma union_bound (hF : Repulsive F) (x : Fin k → Space d) (b : Space d) :
    1 - background F b x ≤ ∑ j, F (x j + b) := by
  have hu (s : Finset (Fin k)) : (∏ i ∈ s, (1-F (x i + b))) ≤ 1 :=
    prod_le_one₀ (fun i _ => sub_nonneg.mpr (hF.le_one _))
      (fun i _ => sub_le_self _ (hF.nonneg _))
  unfold background
  generalize (univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj]
    have h := mul_le_of_le_one_right (hF.nonneg (x j + b)) (hu s)
    linarith only [ih,h]

def penalty (F h : Space d → ℝ) (x : Fin k → Space d) :=
  ∫ b, h b * (1 - background F b x)

lemma background_at (hF : Repulsive F) (x : Fin k → Space d) :
    Measurable (fun b => background F b x) :=
  Finset.measurable_prod _ (fun _ _ => measurable_const.sub
    (hF.meas.comp (measurable_const.add measurable_id)))

lemma weighted_background_int (hF : Repulsive F) (hh : Repulsive h) (x : Fin k → Space d) :
    Integrable (fun b => h b * background F b x) volume := by
  refine hh.integrable.mul_bdd (c := 1) (background_at hF x).aestronglyMeasurable
    (.of_forall fun b => ?_)
  rw [Real.norm_of_nonneg (background_range hF _ _).1]
  exact (background_range hF b x).2

lemma penalty_le (hF : Repulsive F) (hh : Repulsive h) (x : Fin k → Space d) :
    0 ≤ penalty F h x ∧ penalty F h x ≤ ∑ j, overlap F h (x j) := by
  have hi : Integrable (fun b => h b * (1 - background F b x)) volume := by
    simpa only [mul_sub,mul_one] using!
      (hh.integrable.sub (weighted_background_int hF hh x))
  have hu (j : Fin k) := overlap_int hF hh (x j)
  refine ⟨integral_nonneg (fun b => mul_nonneg (hh.nonneg _)
    (sub_nonneg.mpr (background_range hF _ _).2)),?_⟩
  unfold overlap
  rw [← integral_finsetSum _ (fun j _ => hu j)]
  refine integral_mono hi (integrable_finsetSum _ (fun j _ => hu j)) fun b => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (union_bound hF x b) (hh.nonneg b)

lemma pointwise (hF : Repulsive F) (hh : Repulsive h) (x : Fin k → Space d) :
    kernel F (fun _ => 1) x * penalty F h x ≤ costSum F h x := by
  have hp := penalty_le hF hh x
  refine (mul_le_mul (kernel_bound hF x) hp.2 hp.1
    (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hF.nonneg _)).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [marked,reach,t.point_increments]
  rfl

end
end MayerRatios.Variation.LastStep
