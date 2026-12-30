module

public import MayerRatios.ShoreFolnerCoeff
public import MayerRatios.Bulk

@[expose] public section

namespace MayerRatios.Shore.Coverage

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {r : ℝ} {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ}

/-- A majorant at the boundary controls the absolute error at every smaller radius. -/
lemma coefficient_error (hr : 0 ≤ r) (hs : Summable (fun k => |u k| * r^k))
    (hb : ∀ n k, |v n k| ≤ |u k|) (hc : ∀ k, Tendsto (fun n => v n k) atTop (𝓝 (u k))) :
    Tendsto (fun n => ∑' k, |u k - v n k| * r^k) atTop (𝓝 0) ∧
    ∀ n, Summable (fun k => |u k - v n k| * r^k) := by
  have h (n k : ℕ) : ‖|u k - v n k| * r^k‖ ≤ 2 * (|u k| * r^k) := by
    rw [Real.norm_of_nonneg (by positivity),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr k)
    exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add le_rfl (hb n k))
  refine ⟨?_,fun n => Summable.of_norm_bounded (hs.mul_left 2) (h n)⟩
  have hlim (k : ℕ) : Tendsto (fun n => |u k - v n k| * r^k) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,zero_mul] using
      ((tendsto_const_nhds (x := u k)).sub (hc k)).abs.mul_const (r^k)
  have he := tendsto_tsum_of_dominated_convergence (g := fun _ => 0)
    (f := fun n k => |u k - v n k| * r^k) (hs.mul_left 2) hlim (.of_forall h)
  simpa only [tsum_zero] using he

lemma power_bound (a : ℝ) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(a:ℂ)*z^k‖ ≤ |a| * r^k := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (abs_nonneg _)

lemma disk_limit (hr : 0 ≤ r) (hs : Summable (fun k => |u k| * r^k))
    (hb : ∀ n k, |v n k| ≤ |u k|) (hc : ∀ k, Tendsto (fun n => v n k) atTop (𝓝 (u k))) :
    TendstoUniformlyOn (fun n z => ∑' k, (v n k : ℂ) * z^k)
      (fun z => ∑' k, (u k : ℂ) * z^k) atTop {z : ℂ | ‖z‖ ≤ r} := by
  obtain ⟨hl,he⟩ := coefficient_error hr hs hb hc
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  have ha := Summable.of_norm_bounded (f := fun k => (u k : ℂ)*z^k) hs
    (fun k => power_bound _ _ hz)
  have hd : Summable (fun k => (v n k : ℂ) * z^k) :=
    Summable.of_norm_bounded hs fun k => (power_bound _ _ hz).trans
      (mul_le_mul_of_nonneg_right (hb n k) (pow_nonneg hr k))
  rw [dist_eq_norm,← ha.tsum_sub hd]
  refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm (ha.sub hd).norm).trans
    (Summable.tsum_le_tsum ?_ (ha.sub hd).norm (he n))) hn
  intro k
  change ‖(u k : ℂ)*z^k - (v n k : ℂ)*z^k‖ ≤ _
  rw [← sub_mul,← Complex.ofReal_sub]
  exact power_bound _ _ hz

end
end MayerRatios.Shore.Coverage
