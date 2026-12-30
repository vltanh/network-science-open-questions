module

public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped NNReal

namespace Normal

def coeff (F : ℂ → ℂ) (n : ℕ) := iteratedDeriv n F 0 / (n.factorial:ℂ)

lemma expansion {r : ℝ} {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (ball 0 r))
    {z : ℂ} (hz : ‖z‖ < r) : ∑' n, coeff F n * z^n = F z := by
  refine Eq.trans ?_ (Complex.taylorSeries_eq_on_ball hf (mem_ball_zero_iff.mpr hz))
  apply tsum_congr
  intro n
  simp only [coeff,sub_zero,smul_eq_mul,div_eq_mul_inv]
  ring

lemma estimate {s r M : ℝ} {F : ℂ → ℂ} (hs : 0 < s) (hsr : s < r)
    (hf : DifferentiableOn ℂ F (ball 0 r)) (h : ∀ z, ‖z‖ < r → ‖F z‖ ≤ M) (n : ℕ) :
    ‖coeff F n‖ ≤ M / s^n := by
  have hb : ∀ z ∈ sphere (0:ℂ) s, ‖F z‖ ≤ M := by
    intro z hz
    exact h z (lt_of_eq_of_lt (by simpa only [mem_sphere,dist_zero_right] using hz) hsr)
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hs
    (hf.diffContOnCl_ball (closedBall_subset_ball hsr)) hb
  rw [coeff,norm_div,Complex.norm_natCast]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hn]
  exact he.trans_eq (by ring)

lemma analytic {s M : ℝ} {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ M / s^n) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n, a n * z^n) (ball 0 s) := by
  intro z hz
  obtain ⟨r,hr,hrs⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  have hs : 0 < s := hr0.trans hrs
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let u : ℝ≥0 := ⟨r,hr0.le⟩
  have h : (u : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ r/s)
        ((div_lt_one hs).mpr hrs)).mul_left M)
    intro n
    simp only [p,FormalMultilinearSeries.ofScalars_norm]
    exact (mul_le_mul_of_nonneg_right (hb n) (by positivity : 0 ≤ r^n)).trans_eq
      (by rw [div_pow]; ring)
  have he : (fun z : ℂ => ∑' n, a n * z^n) = p.sum :=
    funext fun w => (FormalMultilinearSeries.ofScalars_sum_eq a w).symm
  rw [he]
  apply (p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr (show 0 < u from hr0)).trans_le h)).analyticAt_of_mem
  rw [mem_eball,edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < u from hr)) h

end Normal

/-- Normal family argument on a fixed smaller disk, by extraction of Taylor coefficients. -/
lemma extract_limit {s r M : ℝ} (hs : 0 < s) (hsr : s < r) {F : ℕ → ℂ → ℂ}
    (hf : ∀ j, DifferentiableOn ℂ (F j) (ball 0 r))
    (hb : ∀ j z, ‖z‖ < r → ‖F j z‖ ≤ M) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (ball 0 s) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z, ‖z‖ < s → Tendsto (fun j => F (φ j) z) atTop (𝓝 (A z)) := by
  have hc := isCompact_univ_pi (fun n : ℕ => isCompact_closedBall (0:ℂ) (M / s^n))
  obtain ⟨a,ha,φ,hφ,ht⟩ := hc.tendsto_subseq (x := fun j => Normal.coeff (F j))
    (fun j n _ => mem_closedBall_zero_iff.mpr (Normal.estimate hs hsr (hf j) (hb j) n))
  refine ⟨_,Normal.analytic (a := a) (s := s) (M := M)
    (fun n => mem_closedBall_zero_iff.mp (ha n trivial)),φ,hφ,?_⟩
  intro z hz
  have he : (fun j => F (φ j) z) =
      (fun j => ∑' n, Normal.coeff (F (φ j)) n * z^n) := by
    funext j
    exact (Normal.expansion (hf _) (hz.trans hsr)).symm
  rw [he]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ ‖z‖/s)
      ((div_lt_one hs).mpr hz)).mul_left M)
    (fun n => (tendsto_pi_nhds.mp ht n).mul_const _) ?_
  refine Eventually.of_forall fun j n => ?_
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (Normal.estimate hs hsr (hf _) (hb _) n)
    (by positivity : 0 ≤ ‖z‖^n)).trans_eq (by rw [div_pow]; ring)

end
end MayerRatios.Barrier
