module

public import MayerRatios.CircleDomain
public import MayerRatios.ProfileRoot
public import MayerRatios.FrontExterior
public import MayerRatios.ProfileProduct

@[expose] public section

namespace MayerRatios.Profile

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Continuation Front Shore
variable {d : ℕ} {f g v : Space d → ℝ} {z : ℂ}

lemma shift_gate (hv : Gate v) (x : Space d) : Gate (fun y => v (x+y)) :=
  ⟨hv.meas.comp (measurable_const.add measurable_id),fun _ => hv.nonneg _,fun _ => hv.le_one _⟩

lemma site_term (hf : Repulsive f) (hv : Gate v) (x : Space d) (n : ℕ) (w : ℂ) :
    (((growth f)⁻¹ ^ n * coefficient f (fun y => v (x+y)) n : ℝ) : ℂ) * w^n =
      (((-1:ℝ)^n * atRoot f v x n : ℝ) : ℂ) * (-(radius f:ℂ)*w)^n := by
  have hm : 0 < mass f := hf.pos
  rw [weightedRoot hf hv,radius]
  push_cast
  have hc : (mass f:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [← mul_assoc ((-1:ℂ)^n),← mul_pow,mul_pow (-((mass f:ℂ)*growth f)⁻¹),
    mul_mul_mul_comm (((-1:ℂ)*mass f)^n),← mul_pow]
  have h : (-1:ℂ) * mass f * -((mass f:ℂ)*growth f)⁻¹ = (growth f:ℂ)⁻¹ := by
    rw [neg_mul,one_mul,neg_mul_neg,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hc,mul_one]
  rw [h,mul_assoc]

lemma rooted_germ (hf : Repulsive f) (hv : Gate v) (hi : Integrable v) (x : Space d)
    (w D : ℂ)
    (hs : HasSum (fun n => (((growth f)⁻¹ ^ n *
      coefficient f (fun y => v (x+y)) n : ℝ) : ℂ) * w^n) D) :
    grand f (blocked f v x) (-(radius f:ℂ)*w) = D * grand f v (-(radius f:ℂ)*w) := by
  have hd : HasSum (fun n => (((-1:ℝ)^n * atRoot f v x n : ℝ) : ℂ) *
      (-(radius f:ℂ)*w)^n) D := hs.congr_fun fun n => (site_term hf hv x n w).symm
  have hv' : Field v := ⟨hv.meas,hv.nonneg,hi⟩
  have hu := Finite.gas_summable _ _ (Fields.coeff_range hf hv') (-(radius f:ℂ)*w)
  rw [← hd.tsum_eq,grand,grand,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    hd.summable.norm hu.norm]
  refine tsum_congr fun n => ?_
  rw [pinnedProduct hf hv hi x,convolution,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Complex.ofReal_mul]
  rw [mul_mul_mul_comm (_:ℂ) ((-(radius f:ℂ)*w)^i),← pow_add,Nat.add_sub_of_le hi']

lemma connected : IsPreconnected domain := by
  have hs : StarConvex ℝ 0 domain := by
    rw [starConvex_zero_iff]
    intro x hx a ha ha'
    rw [Complex.real_smul]
    exact domain_star x hx a ⟨ha,ha'⟩
  exact (hs.isPathConnected (disc (by simp))).isConnected.isPreconnected

lemma inherited (hd : 0 < d) (hf : Repulsive f) (hv : Gate v) (hi : Integrable v)
    (x : Space d)
    (hz : ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)) (he : grand f v z = 0) :
    grand f (blocked f v x) z = 0 := by
  obtain ⟨D,hD,hd'⟩ := Ghost.siteContinuation hd hf (shift_gate hv x)
  have hv' : Field v := ⟨hv.meas,hv.nonneg,hi⟩
  let t := fun w : ℂ => -(radius f:ℂ) * w
  have ht : Differentiable ℂ t := differentiable_id.const_mul _
  have hn (a : Space d → ℝ) (ha : Field a) : AnalyticOnNhd ℂ (grand f a ∘ t) domain :=
    ((Exterior.grand_entire hf ha).1.comp ht).differentiableOn.analyticOnNhd domain_open
  have hg : AnalyticOnNhd ℂ D domain :=
    (show DifferentiableOn ℂ D domain from fun w hw =>
      (hd' w hw).differentiableWithinAt).analyticOnNhd domain_open
  have h₀ : (0:ℂ) ∈ domain := disc (by simp)
  have hr := (activityLaw hd hf).1
  have eq : grand f (blocked f v x) ∘ t =ᶠ[𝓝 (0:ℂ)] D * (grand f v ∘ t) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    exact rooted_germ hf hv hi x w _ (hD w (mem_ball_zero_iff.mp hw))
  have H := (hn _ (Fields.blocked_field hf hv' x)).eqOn_of_preconnected_of_eventuallyEq
    (hg.mul (hn v hv')) connected h₀ eq (mapped hr z hz)
  have ht' : t (-z/(radius f:ℂ)) = z := by
    unfold t
    rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  simpa only [Function.comp_apply,ht',he,mul_zero] using H

end
end MayerRatios.Profile
