module

public import CliqueSubdivisions.PivotScales

/-! The preceding degree threshold supplies the remaining roots. For a cubic
threshold, the surplus gives the required lower bound under a degree cap. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest

variable {n R D d : ℕ} {t u ε : ℝ}

lemma surplus_mono : Monotone (coreSurplus (n := n)) := by
  intro S T h
  have he := host_mono h
  unfold coreSurplus
  apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (core_mono he)
    fun _ _ _ => Nat.zero_le _)
  intro i _
  exact Nat.sub_le_sub_right (card_le_card (nbr_mono he (core_mono he) i)) _

lemma size_mono : Monotone (coreSize (n := n)) := by
  intro S T h
  exact card_le_card (core_mono (host_mono h))

lemma surplus_bound {S : EdgeSet n} (h : ¬ hubs (D+1) 1 S) :
    coreSurplus S ≤ supply (host S) 3 * D := by
  let F := host S
  let d (i : Fin n) := (nbr F (core F) i).card
  have hd (i) (hi : i ∈ core F) : d i ≤ D := by
    by_contra! he
    exact h (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩)
  calc
    _ ≤ ∑ i ∈ core F, if 3 ≤ d i then D else 0 := by
      refine sum_le_sum ?_
      intro i hi
      change d i - 2 ≤ _
      have := hd i hi
      split <;> omega
    _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul];rfl

lemma lower_scale (hd : 4 ≤ d) (h : d < D) (ht : 0 < t) (hu : 0 < u) :
    ∀ᶠ n in atTop, edgeProb n d u ≤ edgeProb n D t := by
  have hD := hd.trans h.le
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hex := sub_pos.mpr (one_div_lt_one_div_of_lt hd' (Nat.cast_lt.mpr h))
  have ht' := (tendsto_rpow_atTop hex).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,edge_scale D hD t ht,edge_scale d hd u hu,
    ht'.eventually (eventually_ge_atTop (u/t))] with n hn h₁ h₂ hh
  have hn' : 0 < (n:ℝ) := by positivity
  change u / t ≤ (n:ℝ) ^ _ at hh
  rw [Real.rpow_sub hn',div_le_div_iff₀ ht (show 0 < (n:ℝ)^(1/(D:ℝ)) by positivity),← h₁,← h₂] at hh
  have h₃ : (n:ℝ) * edgeProb n d u - 1 ≤ (n:ℝ) * edgeProb n D t - 1 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (factor_pos hn d) (factor_pos hn D))
    unfold factorD
    linarith only [hh]
  exact le_of_mul_le_mul_left (by linarith only [h₃]) hn'

lemma count_positive (hD : 4 ≤ D) (b : ℕ) (ht : 0 < t) :
    Tendsto (fun n => prob (independent (edgeProb n D t)) (hubs (n := n) D b))
      atTop (𝓝 (tail (intensity D t) b)) :=
  positive_count_limit D b hD t ht (profiles hD) (positive_simplicity D (profiles hD))

def lower (D R : ℕ) (S : EdgeSet n) := D = 4 ∨ hubs (D-1) (2*R) S

lemma lower_high (hD : 4 ≤ D) (R : ℕ) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, prob (independent (edgeProb n D t))
      (fun S : EdgeSet n => ¬ lower D R S) ≤ ε := by
  by_cases he : D = 4
  · exact Eventually.of_forall fun _ => by simpa [prob,lower,he] using hε.le
  have hd : 4 ≤ D-1 := by omega
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop 0).and ((tail_atTop hd (2*R)).eventually_const_lt
    (show 1-ε < 1 by linarith only [hε]))).exists
  filter_upwards [lower_scale hd (show D-1 < D by omega) ht hu,
    (count_positive hd (2*R) hu).eventually_const_lt hu'] with n hp hc
  have hi := independent_mono (edgeProb_mem _ _ _).1 hp (edgeProb_mem _ _ _).2
    (hubs (n := n) (D-1) (2*R)) (hubs_mono _ _)
  have h := hi.trans (prob_mono (edge_nonneg _ _ _) (B := lower D R) (fun _ hs => Or.inr hs))
  rw [prob_not (independent_sum _ _)]
  linarith only [hc,h]

end

end CliqueSubdivisions.Pivot
