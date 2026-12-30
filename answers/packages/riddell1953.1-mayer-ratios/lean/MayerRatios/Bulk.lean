module

public import MayerRatios.Confined
public import MayerRatios.FiniteBulk
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace MayerRatios.Box

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

def density (f : Space d → ℝ) (N n : ℕ) := clusterCoeff f (cube d N) n / (N:ℝ)^d

lemma dominated (hf : Repulsive f) (N n : ℕ) : |density f N n| ≤ |mayer f n| := by
  have h := volumeBound hf (D := cube d N) measurableSet_Icc (cubeFinite d N) n
  rw [cubeVolume] at h
  rw [density,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^d)]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (div_self_le_one _)

lemma error (hd : 0 < d) (hf : Repulsive f)
    (hs : Summable (fun n => |mayer f n| * radius f^n)) :
    Tendsto (fun N => ∑' n, |mayer f n - density f N n| * radius f ^ n) atTop (𝓝 0) ∧
    ∀ N, Summable (fun n => |mayer f n - density f N n| * radius f ^ n) := by
  have hr := (activityLaw hd hf).1
  have h (N n : ℕ) :
      ‖|mayer f n - density f N n| * radius f ^ n‖ ≤ 2 * (|mayer f n| * radius f ^ n) := by
    rw [Real.norm_of_nonneg (by positivity),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₁ := abs_sub (mayer f n) (density f N n)
    linarith only [h₁,dominated hf N n]
  refine ⟨?_,fun N => Summable.of_norm_bounded (hs.mul_left 2) (h N)⟩
  have hlim (n : ℕ) :
      Tendsto (fun N => |mayer f n - density f N n| * radius f ^ n) atTop (𝓝 0) := by
    have h' := volumeLimit hf n
    rw [graphMayer_eq_mayer hf] at h'
    simpa only [density,sub_self,abs_zero,zero_mul] using
      (((tendsto_const_nhds (x := mayer f n)).sub h').abs.mul_const (radius f ^ n))
  have he := tendsto_tsum_of_dominated_convergence (g := fun _ => 0)
    (f := fun N n => |mayer f n - density f N n| * radius f ^ n)
    (hs.mul_left 2) hlim (Eventually.of_forall h)
  simpa only [tsum_zero] using he

lemma normalized_limit (hd : 0 < d) (hf : Repulsive f)
    (hs : Summable (fun n => |mayer f n| * radius f^n)) :
    let P := fun z : ℂ => ∑' n, (mayer f n : ℂ) * z^n
    (∀ z : ℂ, ‖z‖ ≤ radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    TendstoUniformlyOn (fun N z => clusterSum f (cube d N) z / (N:ℂ)^d)
      P atTop {z : ℂ | ‖z‖ ≤ radius f} := by
  intro P
  have h (a : ℝ) (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ radius f) :
      ‖(a:ℂ)*z^n‖ ≤ |a| * radius f^n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (abs_nonneg _)
  have hp (z : ℂ) (hz : ‖z‖ ≤ radius f) :=
    Summable.of_norm_bounded (f := fun n => (mayer f n : ℂ)*z^n) hs
      (fun n => h _ n z hz)
  refine ⟨hp,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨hlim,herr⟩ := error hd hf hs
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN
  intro z hz
  have hb : Summable (fun n => (density f N n : ℂ) * z^n) := by
    refine Summable.of_norm_bounded hs fun n => (h _ _ _ hz).trans ?_
    exact mul_le_mul_of_nonneg_right (dominated hf N n) (pow_nonneg (activityLaw hd hf).1.le _)
  have eq : clusterSum f (cube d N) z / (N:ℂ)^d =
      ∑' n, (density f N n : ℂ) * z^n := by
    rw [clusterSum,← tsum_div_const]
    refine tsum_congr fun n => ?_
    simp [density,div_mul_eq_mul_div]
  unfold P
  rw [eq,dist_eq_norm,← (hp z hz).tsum_sub hb]
  refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm ((hp z hz).sub hb).norm).trans
    (Summable.tsum_le_tsum ?_ ((hp z hz).sub hb).norm (herr N))) hN
  intro n
  change ‖(mayer f n : ℂ)*z^n - (density f N n : ℂ)*z^n‖ ≤ _
  rw [← sub_mul,← Complex.ofReal_sub]
  exact h _ _ _ hz

end
end MayerRatios.Box

namespace MayerRatios

open Filter Topology

/-- Thermodynamic limit of the branch of the logarithm with value zero at the origin. -/
theorem bulkPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let P := fun z : ℂ => ∑' n, (mayer f n : ℂ) * z^n
    (∀ z : ℂ, ‖z‖ ≤ radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    TendstoUniformlyOn (fun N z => clusterSum f (cube d N) z / (N:ℂ)^d)
      P atTop {z : ℂ | ‖z‖ ≤ radius f} := by
  exact Box.normalized_limit hd hf (Finite.absoluteBulk hd hf).1

end MayerRatios
