module

public import CliqueSubdivisions.Histogram

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Marginal

open Histogram

variable {n : ℕ}

/-- The coefficient ensemble is nonempty even on atypically dense cores. -/
private lemma core_weight_pos (S : EdgeSet n) :
    0 < weight (coreSize S) (coreSurplus S) (coreSurplus S) := by
  by_cases hs : coreSize S = 0
  · have he : core (host S) = ∅ := card_eq_zero.mp hs
    exact weight_pos _ (by simp [coreSurplus, he])
  let i : Fin (coreSize S) := ⟨0, Nat.pos_of_ne_zero hs⟩
  let u := coreSurplus S
  let x (j : Fin (coreSize S)) : Fin (u+2) := if j = i then ⟨u, by omega⟩ else 0
  have hx : ∑ j, (x j).val = u := by
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji; simp [x, hji]
    · simp
  apply sum_pos'
  · intro y _
    split
    · exact prod_nonneg fun _ _ => by unfold coeff; positivity
    exact le_rfl
  refine ⟨x, mem_univ _, ?_⟩
  rw [ite_eq_left hx]
  exact prod_pos fun _ _ => by unfold coeff; positivity

private lemma core_mass_nonneg (S : EdgeSet n) (y : ℕ → ℕ) :
    0 ≤ completeMass (coreSize S) (coreSurplus S) (coreSurplus S) y := by
  rw [complete_extend, extendMass]
  split
  · exact div_nonneg (raw_nonneg _ _ _ _) (core_weight_pos S).le
  exact le_rfl

private lemma core_mass_sum (S : EdgeSet n) :
    HasSum (completeMass (coreSize S) (coreSurplus S) (coreSurplus S)) 1 := by
  let s := coreSize S
  let u := coreSurplus S
  have h : HasSum (rawMass s u u) (weight s u u) := by
    unfold rawMass weight
    apply hasSum_sum
    intro x _
    by_cases hx : (∑ j, (x j).val) = u
    · simpa only [hx, ite_true, true_and] using
        hasSum_ite_eq' (highCounts x) (∏ j, coeff (x j).val)
    simp [hx]
  have hh := h.div_const (weight s u u)
  rw [div_self (core_weight_pos S).ne'] at hh
  rw [complete_extend]
  exact extend_sum_mass hh

private lemma coefficient_sum (w : EdgeSet n → ℝ) :
    HasSum (coefficientMixture w) (∑ S, w S) := by
  apply hasSum_sum
  intro S _
  simpa only [mul_one] using (core_mass_sum S).mul_left (w S)

lemma graph_sum (w : EdgeSet n → ℝ) : HasSum (graphMass w) (∑ S, w S) := by
  unfold graphMass prob
  exact hasSum_sum fun S _ => hasSum_ite_eq' (coreCounts S) (w S)

private lemma graph_event (w : EdgeSet n → ℝ) (E : (ℕ → ℕ) → Prop) :
    HasSum (fun y => if E y then graphMass w y else 0)
      (prob w (fun S => E (coreCounts S))) := by
  let w' (S : EdgeSet n) := if E (coreCounts S) then w S else 0
  refine (graph_sum w').congr_fun ?_
  intro y
  unfold graphMass prob
  by_cases h : E y
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro S _
    by_cases hs : coreCounts S = y <;> simp [w', hs, h]
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro S _
  by_cases hs : coreCounts S = y <;> simp [w', hs, h]

lemma event_bound (w : EdgeSet n → ℝ) (E : (ℕ → ℕ) → Prop)
    {p : (ℕ → ℕ) → ℝ} {v : ℝ} (hp : Summable p)
    (hv : HasSum (fun y => if E y then p y else 0) v) :
    |prob w (fun S => E (coreCounts S)) - v| ≤ 2 * variation (graphMass w) p := by
  rw [variation, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← Real.norm_eq_abs]
  apply ((graph_event w E).sub hv).norm_le_of_bounded
    ((graph_sum w).summable.sub hp).abs.hasSum
  intro y
  by_cases h : E y <;> simp [h, Real.norm_eq_abs]

end Marginal

open Marginal Histogram in
theorem core_histogram_limit (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ)
    (hw : ∀ n S, 0 ≤ w n S) (hw₁ : ∀ n, ∑ S, w n S = 1)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : TightProfiles w ζ) (hsimple : SimplicityComparison w) :
    Tendsto (fun n => variation (graphMass (w n)) (poissonSequence (degreeRates n (ζ n))))
      atTop (𝓝 0) := by
  have hm := histogram_mixture (Ω := EdgeSet) ζ w (fun _ => coreSize) (fun _ => coreSurplus)
    (fun _ S => completeMass (coreSize S) (coreSurplus S) (coreSurplus S)) hw hw₁
    (fun _ => core_mass_nonneg) (fun _ => core_mass_sum) hζ hzeta hlarge htight
    (by simp [variation])
  unfold SimplicityComparison at hsimple
  have hh := hsimple.add hm
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => variation_nonneg _ _) ?_
  filter_upwards [hζ] with n hz
  exact variation_triangle (graph_sum (w n)).summable (coefficient_sum (w n)).summable
    (sequence_sum (degree_nonneg n hz) (degree_summable _ _)).summable

end

end CliqueSubdivisions
