module

public import MayerRatios.SoftControlShell
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace MayerRatios.Soft.Polydisk

open Filter Topology MeasureTheory Slit Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {s z : ℂ} {R b q : ℝ}

def scale (R : ℝ) := 12 * Real.exp (6*R)

/-- The geometric majorant has ratio at most one half on the enlarged polydisk. -/
structure Estimate (f : Space 1 → ℝ) (R q : ℝ) : Prop where
  law : Law f
  size : 1 ≤ R
  pos : 0 < q
  unit : q ≤ 1
  decay : q*R ≤ 1/2
  small : short f ≤ q^2/(scale R)^2

namespace Estimate

variable (h : Estimate f R q)
include h

lemma bound (hs : ‖s‖ ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖corr f s n (gap f) * z^n‖ ≤ scale R * (q*R)^n := by
  have hm := (memory h.law (gap_state h.law) h.size hs h.pos h.unit h.small n).1
  rw [norm_mul,norm_pow,mul_pow,← mul_assoc]
  exact mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hz n)
    (by positivity) ((norm_nonneg _).trans hm)

lemma summable (hs : ‖s‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun n => corr f s n (gap f) * z^n) := by
  have hp := mul_nonneg h.pos.le (zero_le_one.trans h.size)
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hp (h.decay.trans_lt (by norm_num))).mul_left _)
    (h.bound hs hz)

lemma analytic {g j : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w) (hj : AnalyticAt ℂ j w)
    (hs : ‖g w‖ < R) (hz : ‖j w‖ < R) :
    AnalyticAt ℂ (fun x => kernel f (g x) (j x)) w := by
  have hu : ∀ᶠ x in 𝓝 w, AnalyticAt ℂ g x ∧ AnalyticAt ℂ j x ∧ ‖g x‖ < R ∧ ‖j x‖ < R :=
    hg.eventually_analyticAt.and (hj.eventually_analyticAt.and
      ((hg.continuousAt.norm.tendsto.eventually_lt_const hs).and
        (hj.continuousAt.norm.tendsto.eventually_lt_const hz)))
  obtain ⟨U,hU,ho,hw⟩ := mem_nhds_iff.mp hu
  let F := fun (n : ℕ) (x : ℂ) => corr f (g x) n (gap f) * (j x)^n
  have hd (n : ℕ) : DifferentiableOn ℂ (F n) U := by
    intro x hx
    have ha := (entire h.law (gap_state h.law) n).analyticAt (g x)
    exact (((ha.comp (hU hx).1).mul ((hU hx).2.1.pow n)).differentiableAt).differentiableWithinAt
  have hp := mul_nonneg h.pos.le (zero_le_one.trans h.size)
  have hm := (summable_geometric_of_lt_one hp (h.decay.trans_lt (by norm_num))).mul_left (scale R)
  have ha := Complex.differentiableOn_tsum_of_summable_norm (F := F) hm hd ho
    (fun n x hx => h.bound (hU hx).2.2.1.le (hU hx).2.2.2.le n)
  exact analyticAt_const.sub (hg.mul (ha.analyticOnNhd ho w hw))

lemma tail (hs : ‖s‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖∑' n : ℕ, corr f s (n+1) (gap f) * z^(n+1)‖ ≤ scale R * (q*R) * 2 := by
  have hp := mul_nonneg h.pos.le (zero_le_one.trans h.size)
  have hm := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (scale R * (q*R))
  have hd (n : ℕ) : ‖corr f s (n+1) (gap f) * z^(n+1)‖ ≤ scale R * (q*R) * (1/2)^n := by
    refine (h.bound hs hz (n+1)).trans ?_
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h.decay n)
      (mul_nonneg (by unfold scale; positivity) hp)
  have ht := (Summable.of_norm_bounded hm hd).norm
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hd hm).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma real {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) : (kernel f x y).im = 0 := by
  have hx' : ‖(x:ℂ)‖ ≤ R := by simpa using hx
  have hy' : ‖(y:ℂ)‖ ≤ R := by simpa using hy
  rw [kernel,Complex.sub_im,Complex.im_ofReal_mul,Complex.im_tsum (h.summable hx' hy')]
  simp [← Complex.ofReal_pow,corr_real h.law (gap_state h.law)]

lemma close (hb : b ∈ Set.Icc (3:ℝ) 6) (hf : distance b f ≤ q)
    (hs : ‖s‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖kernel f s z - factor b s‖ ≤ R * (Real.exp (6*R) * q + scale R * (q*R) * 2) := by
  have ha := (zero_error h.law b hs).trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  have ht := h.tail hs hz
  rw [kernel,← shell_value hb s,sub_sub_sub_cancel_left,norm_sub_rev,← mul_sub,norm_mul,
    (h.summable hs hz).tsum_eq_zero_add,pow_zero,mul_one,add_sub_right_comm]
  exact mul_le_mul hs ((norm_add_le _ _).trans (add_le_add ha ht))
    (norm_nonneg _) (zero_le_one.trans h.size)

end Estimate

lemma choose_ratio (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q*R ≤ 1/2 ∧
      R * (Real.exp (6*R) * q + scale R * (q*R) * 2) ≤ ε := by
  let cost := fun q : ℝ => R * (Real.exp (6*R) * q + scale R * (q*R) * 2)
  have hc : Continuous cost := by unfold cost; fun_prop
  have hr : Continuous (fun q : ℝ => q*R) := by fun_prop
  have h₁ := (hc.tendsto 0).eventually_lt_const (show cost 0 < ε by simpa [cost] using he)
  have h₂ := (hr.tendsto 0).eventually_lt_const (show (0:ℝ)*R < 1/2 by norm_num)
  have h₃ : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q ≤ 1 ∧ q*R ≤ 1/2 ∧ cost q ≤ ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds] with q h h' h''
    exact ⟨h.1,h.2.le,h''.le,h'.le⟩
  exact h₃.exists

end
end MayerRatios.Soft.Polydisk
