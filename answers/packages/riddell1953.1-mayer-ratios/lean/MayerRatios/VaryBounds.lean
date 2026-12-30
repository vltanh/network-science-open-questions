module

public import MayerRatios.Vary
public import MayerRatios.SharpEdge

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

lemma series_to_radius (hd : 0 < d) (hf : Repulsive f) {x M : ℝ} (hx : 0 < x)
    (hb : ∀ n, raw f n * x^(n+1) ≤ M) : x ≤ radius f := by
  have hm : 0 < mass f := hf.pos
  have h₁ (n : ℕ) : rooted f n * (mass f * x)^n ≤ 1 := by
    by_contra! hc
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M/x) hc
    have hp (j : ℕ) : rooted f n ^ j ≤ rooted f (n*j) := by
      induction j with
      | zero => simp [Tree.rooted_base hf]
      | succ j ih =>
        rw [pow_succ,Nat.mul_succ]
        exact (mul_le_mul_of_nonneg_right ih
          (zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1)).trans ((treeBounds hf).1 _ _)
    apply (not_lt_of_ge (hb (n*k)))
    rw [div_lt_iff₀ hx,mul_pow,←pow_mul] at hk
    refine hk.trans_le ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp k) (by positivity)) hx.le).trans_eq ?_)
    rw [raw,mul_pow,pow_succ]
    ring
  let S := {s : ℝ | ∃ n : ℕ, 0 < n ∧ s = Real.log (rooted f n)/n}
  have hn : S.Nonempty := ⟨_,1,by norm_num,rfl⟩
  have hg : growth f ≤ (mass f*x)⁻¹ := by
    rw [growth,← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
    refine csSup_le hn ?_
    rintro s ⟨n,hn,rfl⟩
    have hr := zero_lt_one.trans_le ((growthBounds hd hf).2.2.1 n).1
    have hlog := Real.log_le_log (mul_pos hr (pow_pos (mul_pos hm hx) n)) (h₁ n)
    rw [Real.log_mul hr.ne' (by positivity), Real.log_pow,Real.log_one] at hlog
    rw [Real.log_inv,div_le_iff₀ (by positivity)]
    linarith
  have hp : 0 < growth f := Real.exp_pos _
  rw [radius, le_inv_comm₀ hx (by positivity)]
  rw [inv_eq_one_div,le_div_iff₀ (by positivity)] at hg
  rw [inv_eq_one_div,le_div_iff₀ hx]
  linarith

lemma raw_sum (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hx' : x < radius f) :
    Summable (fun n => raw f n * x^(n+1)) := by
  have hp := radius_pos hf
  have hr : (radius f)⁻¹ * x < 1 := by
    rwa [← div_eq_inv_mul,div_lt_one hp]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (raw_pos hd hf n).le (by positivity))
    ?_ ((summable_geometric_of_lt_one (by positivity) hr).mul_right x)
  intro n
  rw [mul_pow, mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (raw_upper hd hf n) (by positivity)

lemma density_sum (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hx' : x < radius f) :
    HasSum (fun n => raw f n * x^(n+1)) (densityAbs f x) :=
  (raw_sum hd hf hx hx').hasSum

lemma density_pos (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 < x) (hx' : x < radius f) :
    0 < densityAbs f x :=
  (raw_sum hd hf hx.le hx').tsum_pos (fun n => mul_nonneg (raw_pos hd hf n).le (by positivity))
    0 (mul_pos (raw_pos hd hf _) (by positivity))

lemma scaled_density (f : Space d → ℝ) (x : ℝ) :
    densityAbs f x = x * stepSeries (rooted f) (mass f*x) := by
  rw [densityAbs, stepSeries, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [raw,pow_succ,mul_pow]
  ring

end
end MayerRatios.Variation
