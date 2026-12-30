module

public import MayerRatios.SoftInverseDisk
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace MayerRatios.Soft.Inverse

open Filter Topology Slit
open scoped Classical ComplexConjugate
noncomputable section

variable {f : Space 1 → ℝ} {s z : ℂ} {b M δ N η x : ℝ} {U : Set ℂ}

/-- Approximation of the inverse by iteration from zero. -/
def iterate (b : ℝ) (f : Space 1 → ℝ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n+1, s => step b f s (iterate b f n s)

def limit (b : ℝ) (f : Space 1 → ℝ) (s : ℂ) : ℂ :=
  limUnder atTop (fun n => iterate b f n s)

lemma Bounds.iterate_bound (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (n : ℕ) : ‖iterate b f n s‖ ≤ N := by
  induction n with
  | zero => simpa only [iterate,norm_zero] using h.nonneg
  | succ n ih => exact h.step_bound hc hs ih

lemma Bounds.iterate_analytic (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (n : ℕ) : AnalyticAt ℂ (iterate b f n) s := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    have hk := hc.along (iterate b f n) s (h.arg s hs)
      ((h.iterate_bound hc hs n).trans h.inner) ih
    exact (h.change_analytic hs).add (ih.mul (analyticAt_const.sub
      (hk.div (analytic_factor b s) (h.ne s hs))))

lemma Bounds.step_real (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hx : (x:ℂ) ∈ U) (hz : ‖z‖ ≤ N) (hi : z.im = 0) : (step b f x z).im = 0 := by
  have hre : (z.re:ℂ) = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)
  have h₁ : |x| ≤ M := by simpa using h.arg _ hx
  have h₂ : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans (hz.trans h.inner)
  have hk : conj (kernel f x z) = kernel f x z := by
    rw [← hre]
    exact Complex.conj_eq_iff_im.mpr (hc.real x z.re h₁ h₂)
  apply Complex.conj_eq_iff_im.mp
  simp [step,change,factor_real,hk,Complex.conj_eq_iff_im.mpr hi]

lemma Bounds.iterate_real (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hx : (x:ℂ) ∈ U) (n : ℕ) : (iterate b f n x).im = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact h.step_real hc hx (h.iterate_bound hc hx n) ih

lemma Bounds.increment (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (n : ℕ) :
    dist (iterate b f n s) (iterate b f (n+1) s) ≤ N * (1/2)^n := by
  induction n with
  | zero =>
    rw [iterate,dist_zero_left,pow_zero,mul_one]
    exact h.iterate_bound hc hs 1
  | succ n ih =>
    calc
      _ ≤ (1/2) * dist (iterate b f n s) (iterate b f (n+1) s) :=
        h.contract hc hs (h.iterate_bound hc hs n) (h.iterate_bound hc hs (n+1))
      _ ≤ (1/2) * (N * (1/2)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

lemma Bounds.converges (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) : Tendsto (fun n => iterate b f n s) atTop (𝓝 (limit b f s)) :=
  (cauchySeq_of_le_geometric (1/2) N (f := fun n => iterate b f n s)
    one_half_lt_one (h.increment hc hs)).tendsto_limUnder

/-- The bound on the geometric tail is independent of the parameter. -/
lemma Bounds.uniform (h : Bounds b M δ N η U) (hc : Control b M δ f) :
    TendstoUniformlyOn (iterate b f) (limit b f) atTop U := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have ht : Tendsto (fun n : ℕ => N * (1/2:ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        one_half_lt_one).const_mul N).div_const (1-1/2)
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn s hs
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2) N one_half_lt_one
    (h.increment hc hs) (h.converges hc hs) n).trans_lt hn

lemma Bounds.analytic (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (ho : IsOpen U) : AnalyticOnNhd ℂ (limit b f) U := by
  have ha : ∀ n, AnalyticOnNhd ℂ (iterate b f n) U :=
    fun n _ hs => h.iterate_analytic hc hs n
  exact ((h.uniform hc).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (ha n).differentiableOn) ho).analyticOnNhd ho

lemma Bounds.limit_bound (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) : ‖limit b f s‖ ≤ N :=
  le_of_tendsto (h.converges hc hs).norm (Eventually.of_forall (h.iterate_bound hc hs))

lemma Bounds.fixed (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) : step b f s (limit b f s) = limit b f s := by
  have ht := h.converges hc hs
  have ha := h.step_analytic hc hs ((h.limit_bound hc hs).trans h.inner)
  exact tendsto_nhds_unique (ha.continuousAt.tendsto.comp ht) (ht.comp (tendsto_add_atTop_nat 1))

lemma Bounds.unique (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (hz : ‖z‖ ≤ N) (he : s = z * kernel f s z) : limit b f s = z := by
  have hd := h.contract hc hs (h.limit_bound hc hs) hz
  rw [h.fixed hc hs,(step_iff (h.ne s hs)).mpr he] at hd
  exact dist_le_zero.mp (by linarith only [hd])

lemma Bounds.limit_real (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hx : (x:ℂ) ∈ U) : (limit b f x).im = 0 := by
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (h.converges hc hx)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (h.iterate_real hc hx n).symm)

lemma Bounds.error (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) : ‖limit b f s - change b s‖ ≤ η := by
  have he := h.step_error hc hs ((h.limit_bound hc hs).trans h.inner)
  rwa [h.fixed hc hs] at he

end
end MayerRatios.Soft.Inverse
