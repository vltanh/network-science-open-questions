module

public import LastCycles.PoissonAsymptotic

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

open Filter Topology

variable {f g h : ℝ → ℝ} {k c : ℝ}

lemma exponential_lower (hk : 0 < k)
    (hf : ∀ᶠ x in atTop, HasDerivAt f (g x) x ∧ 0 ≤ k*f x + g x)
    {a : ℝ} (ha : a < 0) : ∀ᶠ x in atTop, a < f x := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp hf
  have ht : Tendsto (fun x : ℝ => exp (k*x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hk tendsto_id)
  filter_upwards [eventually_ge_atTop s,
    (ht.const_div_atTop (exp (k*s)*f s)).eventually (lt_mem_nhds ha)] with x hx hh
  refine hh.trans_le ?_
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm (f x)]
  refine monotone_lower (fun t => exp (k*t)*f t)
    (fun t => exp (k*t) * (k*f t + g t)) hx ?_
  intro t ht
  obtain ⟨hd,hp⟩ := hs t ht
  exact ⟨((((hasDerivAt_id' t).const_mul k).exp).fun_mul hd).congr_deriv (by ring),
    mul_nonneg (Real.exp_pos _).le hp⟩

lemma damping_square {y b a ε : ℝ} (hk : 0 < k)
    (ha : a ≤ -k/2) (he : |a*c+b| ≤ k*ε/4) :
    0 ≤ (k/2) * ((ε/2)^2 - (y-c)^2) - 2*(y-c)*(a*y+b) := by
  have hh : 2*(y-c)*(a*c+b) ≤ k/2*((y-c)^2+(ε/2)^2) := by
    have hb := mul_le_mul_of_nonneg_left he (abs_nonneg (y-c))
    rw [← abs_mul] at hb
    nlinarith [le_trans (le_abs_self _) hb,
      mul_nonneg hk.le (sq_nonneg (|y-c|-ε/2)),sq_abs (y-c)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (y-c))]

lemma stable_limit (hk : 0 < k) (hg : Tendsto g atTop (𝓝 (-k)))
    (hh : Tendsto h atTop (𝓝 (k*c)))
    (hf : ∀ᶠ x in atTop, HasDerivAt f (g x * f x + h x) x) :
    Tendsto f atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := ((hg.mul_const c).add hh).abs
  rw [neg_mul,neg_add_cancel,abs_zero] at he
  let w (x : ℝ) := (ε/2)^2 - (f x-c)^2
  let u (x : ℝ) := -(2*(f x-c)*(g x*f x+h x))
  have hd : ∀ᶠ x in atTop, HasDerivAt w (u x) x ∧ 0 ≤ (k/2)*w x + u x := by
    filter_upwards [hf,hg.eventually (ge_mem_nhds (show -k < -k/2 by linarith)),
      he.eventually (ge_mem_nhds (show 0 < k*ε/4 by positivity))] with x hf hg hh
    constructor
    · refine ((((hf.sub_const c).fun_pow 2).const_sub ((ε/2)^2))).congr_deriv ?_
      norm_num [u]
    unfold w u
    rw [← sub_eq_add_neg]
    exact damping_square hk hg hh
  filter_upwards [exponential_lower (by positivity : 0 < k/2) hd
    (show -(ε/2)^2 < 0 by nlinarith)] with x hx
  rw [Real.dist_eq]
  unfold w at hx
  nlinarith [sq_abs (f x-c)]

end LastCycles
