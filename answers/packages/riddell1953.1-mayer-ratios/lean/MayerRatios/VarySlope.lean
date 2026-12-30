module

public import MayerRatios.VaryBounds
public import MayerRatios.BranchLaw

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

def derivativeTerm (f : Space d → ℝ) (n : ℕ) (x : ℝ) :=
  (n+1:ℝ) * raw f n * x^n

def slope (f : Space d → ℝ) (x : ℝ) := ∑' n, derivativeTerm f n x

lemma geom {q : ℝ} (hq : 0 ≤ q) (he : q < 1) :
    Summable (fun n : ℕ => (n+1:ℝ) * q^n) := by
  have hu := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq])
  simpa only [pow_one,add_mul,one_mul] using hu.add (summable_geometric_of_lt_one hq he)

lemma derivative_bound (hd : 0 < d) (hf : Repulsive f) {b x : ℝ} (h : ‖x‖ ≤ b) (n : ℕ) :
    ‖derivativeTerm f n x‖ ≤ (n+1:ℝ) * ((radius f)⁻¹ * b)^n := by
  have hp := raw_pos hd hf n
  have hr := radius_pos hf
  rw [derivativeTerm,norm_mul, Real.norm_of_nonneg (by positivity),norm_pow,mul_pow,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (raw_upper hd hf n) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) (by positivity)

lemma deriv_geom (hf : Repulsive f) {b : ℝ} (hb : 0 ≤ b) (hr : b < radius f) :
    Summable (fun n : ℕ => (n+1:ℝ) * ((radius f)⁻¹ * b)^n) := by
  have hr' := radius_pos hf
  refine geom (by positivity) ?_
  rwa [←div_eq_inv_mul, div_lt_one hr']

lemma slope_sum (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hr : x < radius f) :
    HasSum (fun n => derivativeTerm f n x) (slope f x) :=
  (Summable.of_norm_bounded (deriv_geom hf hx hr)
    (derivative_bound hd hf (Real.norm_of_nonneg hx).le)).hasSum

lemma slope_cont (hd : 0 < d) (hf : Repulsive f) {b : ℝ} (hb : 0 ≤ b) (hr : b < radius f) :
    ContinuousOn (slope f) (Set.Icc 0 b) := by
  refine continuousOn_tsum (f := derivativeTerm f)
    (fun i => by unfold derivativeTerm; fun_prop) (deriv_geom hf hb hr) ?_
  intro n x hx
  exact derivative_bound hd hf ((Real.norm_of_nonneg hx.1).le.trans hx.2) n

lemma density_diff (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hr : x < radius f) :
    HasDerivAt (densityAbs f) (slope f x) x := by
  obtain ⟨b,hxb,hb⟩ := exists_between hr
  have h : x ∈ Set.Ioo (-b) b := ⟨by linarith,hxb⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℝ) => raw f n * y^(n+1))
    (g' := derivativeTerm f) (deriv_geom hf (hx.trans hxb.le) hb)
    isOpen_Ioo isPreconnected_Ioo ?_ ?_ h (raw_sum hd hf hx hr) h
  · intro n y _
    convert (hasDerivAt_pow (n+1) y).const_mul (raw f n) using 1
    simp only [derivativeTerm,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  · intro n y hy
    exact derivative_bound hd hf (by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le) n

lemma slope_mono (hd : 0 < d) (hf : Repulsive f) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < radius f) :
    slope f x ≤ slope f y := by
  refine hasSum_le ?_ (slope_sum hd hf hx (hxy.trans_lt hy))
    (slope_sum hd hf (hx.trans hxy) hy)
  intro n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n)
    (mul_nonneg (by positivity) (raw_pos hd hf n).le)

lemma slope_ge (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hr : x < radius f) :
    1 ≤ slope f x := by
  have h : slope f 0 = 1 := by
    rw [slope,tsum_eq_single 0]
    · simp [derivativeTerm,raw_zero hf]
    · exact fun b hb => by simp [derivativeTerm, zero_pow hb]
  exact h.ge.trans (slope_mono hd hf le_rfl hx hr)

lemma slope_eq (f : Space d → ℝ) (x : ℝ) :
    slope f x = stepSeries (fun n : ℕ => (n+1:ℝ)*rooted f n) (mass f*x) := by
  unfold slope stepSeries
  refine tsum_congr fun n => ?_
  rw [derivativeTerm,raw,mul_pow]
  ring

lemma shift_deriv (hd : 0 < d) (hf : Repulsive f) (H : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hr : x < radius f) :
    HasDerivAt (shiftedPoint f H)
      ((1-H*x*slope f x)*Real.exp (-H * densityAbs f x)) x := by
  convert (hasDerivAt_id' x).mul (((density_diff hd hf hx hr).const_mul (-H)).exp) using 1
  · rfl
  · ring

lemma susceptibility_hit (hd : 0 < d) (hf : Repulsive f) {H : ℝ} (hH : 0 < H) :
    ∃ b ∈ Set.Ioo 0 (radius f), 1 < H*b*slope f b := by
  have hm : 0 < mass f := hf.pos
  have hg : 0 < (growth f)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  let r := (growth f)⁻¹
  have hr : 0 < r := hg
  have h₁ := (markedEdge hd hf).1
  have ha := h₁.eventually (eventually_gt_atTop (1/(H * (r/2/mass f))))
  obtain ⟨a,⟨he,hl⟩,hu⟩ := ((ha.and (eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds (half_lt_self hr)))).and self_mem_nhdsWithin).exists
  change a < r at hu
  have hal : 0 < a := (half_pos hr).trans hl
  have hal' : a / mass f < radius f := by
    rw [radius,mul_inv, mul_comm,← div_eq_mul_inv]
    exact (div_lt_div_iff_of_pos_right hm).mpr hu
  refine ⟨a / mass f,⟨by positivity,hal'⟩,?_⟩
  rw [slope_eq,mul_div_cancel₀ _ hm.ne']
  have hv : H * (r/2/mass f) < H * (a/mass f) := by gcongr
  rw [div_lt_iff₀ (by positivity), mul_comm] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right hv.le (by
    have hs := slope_ge hd hf (show 0 ≤ a/mass f by positivity) hal'
    rw [slope_eq, mul_div_cancel₀ _ hm.ne'] at hs
    exact zero_le_one.trans hs))

lemma strictly_cross (hd : 0 < d) (hf : Repulsive f) {H : ℝ} (hH : 0 < H)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyr : y < radius f) :
    H*x*slope f x < H*y*slope f y :=
  mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (mul_lt_mul_of_pos_left hxy hH)
    (slope_mono hd hf hx hxy.le hyr) (mul_nonneg hH.le hx)
    (zero_lt_one.trans_le (slope_ge hd hf (hx.trans hxy.le) hyr))


end
end MayerRatios.Variation
