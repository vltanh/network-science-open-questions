module

public import CliqueSubdivisions.BareUniform
public import CliqueSubdivisions.BareReady

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

variable {n : ℕ} {z : ℝ}

private lemma tail_to_one (b : ℕ) : Tendsto (fun a : ℝ => tail a b) atTop (𝓝 1) := by
  have h (i : ℕ) : Tendsto (fun a : ℝ => Real.exp (-a) * a ^ i / i.factorial) atTop (𝓝 0) := by
    have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const (i.factorial:ℝ)
    rw [zero_div] at he
    simpa only [mul_comm] using he
  simpa [tail] using (tendsto_finsetSum (range b) fun i _ => h i).const_sub 1

lemma poisson_three (z : ℕ → ℝ) (hz : ∀ᶠ n in atTop, 0 < z n)
    (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    Tendsto (fun n => tail (n * tail (z n) 3) 4) atTop (𝓝 1) := by
  apply (tail_to_one 4).comp
  apply tendsto_atTop_mono' _ _ (hg.atTop_div_const (by norm_num : (0:ℝ)<12))
  filter_upwards [hz, hs.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n h h'
  have ha := shifted_atoms (z n) 3
  have hb : poissonAtom (z n) 3 ≤ tail (z n) 3 :=
    (ha.summable.le_tsum 0 (fun i _ => Histogram.atom_nonneg h.le _)).trans_eq ha.tsum_eq
  have he : 1/2 ≤ Real.exp (-z n) := by linarith only [Real.add_one_le_exp (-z n), h']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  norm_num [poissonAtom]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ z n ^ 3 by positivity)]

lemma supply_three (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => prob (w n) (hubs 3 4)) atTop (𝓝 1) := by
  have hl := (ready_prob z w hz hs hg hw hp).const_sub 1
  rw [sub_zero] at hl
  have hb := band_eventually hz hs hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hw,hb,(cap_grows hg).eventually (eventually_ge_atTop 4)] with n h b hB
    have ht := h.law b
    apply sub_le_comm.mp
    rw [← prob_not ht.total]
    exact prob_mono ht.nonneg fun _ hf hr => hf (hB.trans hr.2.2.2.1)
  filter_upwards [hw,hb] with n h b
  exact prob_one (h.law b).nonneg (h.law b).total _

/-- A single error bound valid at every degree at least three. -/
lemma clique_tail_bound (w : EdgeSet n → ℝ) (hw : Law w) (hz : 0 < z)
    {d : ℕ} (hd : 3 ≤ d) :
    |prob w (occurs (⊤ : SimpleGraph (Fin (d+1)))) - tail (n*tail z d) (d+1)| ≤
      (1 - prob w (fun S => ∀ r : ℕ, 3 ≤ r →
        (occurs (⊤ : SimpleGraph (Fin (r+1))) S ↔ hubs r (r+1) S))) +
      (|prob w (hubs 3 4) - tail (n*tail z 3) 4| +
        2 * variation (graphMass w) (poissonSequence (degreeRates n z))) := by
  refine (abs_sub_le _ (prob w (hubs d (d+1))) _).trans (add_le_add ?_ ?_)
  · rw [← prob_not hw.total]
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
    · exact prob_add hw.nonneg fun S h hf ht => hf ((ht d hd).mp h)
    · exact prob_add hw.nonneg fun S h hf ht => hf ((ht d hd).mpr h)
  rcases hd.eq_or_lt with rfl|hd'
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Histogram.variation_nonneg _ _))
  exact (supply_tail_error hd' _ w hz).trans (le_add_of_nonneg_left (abs_nonneg _))

end Bare
end CliqueSubdivisions
