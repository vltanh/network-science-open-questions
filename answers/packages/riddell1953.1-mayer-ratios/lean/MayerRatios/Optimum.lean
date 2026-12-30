module

public import MayerRatios.FlowExtreme
public import MayerRatios.RodEquality
public import MayerRatios.Hard

@[expose] public section

namespace MayerRatios

open Finset MeasureTheory ShiftRoot
open scoped Classical
noncomputable section

namespace Variation.Optimum

private lemma rod_scale {c : ℝ} (hc : 0 < c) :
    Repulsive (rods (c/2)) ∧ mass (rods (c/2)) = c ∧
      c * radius (rods (c/2)) = 2 / Real.exp 1 := by
  have h := hardRods (half_pos hc)
  have hm : mass (rods (c/2)) = c := h.2.1.trans (by ring)
  have hg : growth (rods (c/2)) = Real.exp 1 / 2 := h.2.2.2
  refine ⟨h.1,hm,?_⟩
  rw [radius,hm,hg]
  field_simp

private lemma shorter {c : ℝ} (hc : c ≤ 1) : rods (c/2) ≤ rods (1/2) := by
  intro x
  by_cases hx : |x 0| < c/2
  · have hy : |x 0| < 1/2 := by linarith
    simp only [rods,ite_eq_left hx,ite_eq_left hy,le_refl]
  rw [rods,ite_eq_right hx]
  exact (rods_law (by norm_num : (0:ℝ) < 1/2)).1.nonneg x

private lemma log_gap {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    v + v^2/2 ≤ -Real.log (1-v) := by
  have hp := hv.1
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |v| < 1 by rw [abs_of_pos hp]; exact hv.2)
  have ht := h.summable.sum_le_tsum (range 2) (fun _ _ => by positivity)
  rw [h.tsum_eq] at ht
  norm_num [sum_range_succ] at ht
  linarith only [ht]

private lemma log_cost {c : ℝ} (hc : 1/2 ≤ c) (hu : c ≤ 1) :
    -2*(1-c) ≤ Real.log c := by
  have hp : 0 < c := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  have h := mul_nonneg (show 0 ≤ 2*c-1 by linarith) (sub_nonneg.mpr hu)
  field_simp
  linarith only [h]

private lemma cubic {q v : ℝ} (hq : 0 < q) (hv : 0 < v) :
    3/2*q^2 ≤ v^2/2 + q^3/v := by
  have h := mul_nonneg (sq_nonneg (v-q)) (show 0 ≤ v+2*q by positivity)
  field_simp
  linarith only [h]

/-- The parameter v is one minus half the normalized rod pressure. -/
private lemma parameter {c y : ℝ} (hc : 0 < c) (hy : y ∈ Set.Ioo 0 (radius (rods (c/2)))) :
    ∃ v ∈ Set.Ioo (0:ℝ) 1,
      c * densityAbs (rods (c/2)) y * v = 2*(1-v) ∧
      Real.log (2 / Real.exp 1) - Real.log y = Real.log c - Real.log (1-v) - v := by
  obtain ⟨hf,hm,hr⟩ := rod_scale hc
  let x := c*y
  let Q := edgePressure (rooted (rods (c/2))) x
  have hx : 0 < x := mul_pos hc hy.1
  have hx' : x < 2 / Real.exp 1 := (mul_lt_mul_of_pos_left hy.2 hc).trans_eq hr
  have eq : Q = x * Real.exp (Q/2) ∧
      x * stepSeries (rooted (rods (c/2))) x * (1-Q/2) = Q :=
    (rodPressure (half_pos hc)).1 x hx.le hx'
  have hQ : 0 < Q := (mul_pos hx (Real.exp_pos _)).trans_eq eq.1.symm
  let v := 1-Q/2
  have hD : c * densityAbs (rods (c/2)) y * v = Q := by
    rw [scaled_density,hm,← mul_assoc]
    exact eq.2
  have hv : 0 < v := pos_of_mul_pos_right (hQ.trans_eq hD.symm)
    (mul_pos hc (density_pos (by decide) hf hy.1 hy.2)).le
  have hv' : v < 1 := sub_lt_self _ (half_pos hQ)
  have hw : Q = 2*(1-v) := by unfold v; ring
  refine ⟨v,⟨hv,hv'⟩,hD.trans hw,?_⟩
  have hl := congrArg Real.log (hw.symm.trans eq.1)
  rw [Real.log_mul (by norm_num) (sub_pos.mpr hv').ne',
    Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  unfold x at hl
  rw [Real.log_mul hc.ne' hy.1.ne'] at hl
  rw [Real.log_div (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith only [hl,hw]

/-- Logarithmic cost at a point on the characteristic of the shortened rods. -/
private lemma point_drop {c q y : ℝ} (hq : 0 < q) (hc : 1/2 ≤ c) (he : c = 1-q^3/2)
    (hy : y ∈ Set.Ioo 0 (radius (rods (c/2)))) :
    3/2*q^2 - 2*q^3 ≤
      Real.log (2 / Real.exp 1) - Real.log (shiftedPoint (rods (c/2)) (q^3/2) y) := by
  have hc' : 0 < c := by linarith
  have hu : c ≤ 1 := he.trans_le (sub_le_self _ (by positivity))
  have hD := density_pos (by decide) (rod_scale hc').1 hy.1 hy.2
  obtain ⟨v,hv,hd,hl⟩ := parameter hc' hy
  have h₁ : 2*(1-v) ≤ densityAbs (rods (c/2)) y * v := by
    rw [← hd]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hD.le hu) hv.1.le
  have h₂ : q^3/v - q^3 ≤ q^3/2 * densityAbs (rods (c/2)) y := by
    rw [sub_le_iff_le_add,div_le_iff₀ hv.1]
    linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hq.le 3)]
  rw [shiftedPoint,Real.log_mul hy.1.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [log_cost hc hu,he,log_gap hv,cubic hq hv.1,hl,h₂]

private lemma distance {f g r : Space 1 → ℝ} (hf : Repulsive f) (hg : Repulsive g)
    (hr : Repulsive r) (h₁ : r ≤ f) (h₂ : r ≤ g) :
    (∫ x, |g x - f x|) ≤ (mass g - mass r) + (mass f - mass r) := by
  have hi := hg.integrable.sub' hr.integrable
  have hj := hf.integrable.sub' hr.integrable
  have ha : Integrable (fun x => g x - r x + (f x - r x)) volume := hi.add hj
  refine (integral_mono (hg.integrable.sub' hf.integrable).abs ha ?_).trans_eq ?_
  · intro x
    rw [abs_sub_le_iff]
    constructor <;> linarith only [h₁ x,h₂ x]
  rw [integral_add hi hj,integral_sub hg.integrable hr.integrable,
    integral_sub hf.integrable hr.integrable]
  rfl

private lemma realize {a q : ℝ} (hq : 0 < q) (hu : q < 1/2)
    (ha : a*q^2 < 3/2*q^2 - 2*q^3) :
    ∃ f g : Space 1 → ℝ, Repulsive f ∧ Repulsive g ∧ mass f = 1 ∧ mass g = 1 ∧
      (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, g x = 0 ∨ g x = 1) ∧
      (∫ x, |g x - f x|) ≤ q^3 ∧ a*q^2 < Real.log (radius f) - Real.log (radius g) := by
  let c := 1-q^3/2
  have hH : 0 < q^3/2 := by positivity
  have hc : 1/2 ≤ c := by
    unfold c
    linarith only [pow_le_one₀ (n := 3) hq.le (show q ≤ 1 by linarith)]
  obtain ⟨hf,hfm,hfr⟩ := rod_scale zero_lt_one
  rw [one_mul] at hfr
  obtain ⟨hr,hrm,_⟩ := rod_scale (show 0 < c by linarith)
  obtain ⟨y,hy,hedge,_⟩ := criticalPoint (by decide) hr hH
  have hR : limitingRadius (rods (c/2)) (q^3/2) <
      Real.exp (Real.log (2 / Real.exp 1) - a*q^2) := by
    rw [← hedge]
    apply (Real.log_lt_iff_lt_exp (show 0 < shiftedPoint (rods (c/2)) (q^3/2) y from
      mul_pos hy.1 (Real.exp_pos _))).mp
    linarith only [ha,point_drop hq hc rfl hy]
  obtain ⟨_,⟨g,hg,hge,hgm,hgi,rfl⟩,_,hgr⟩ := (hardInfimum (by decide) hr hH).exists_between hR
  have hmass : mass g = 1 := by
    rw [hrm] at hgm
    unfold c at hgm
    linarith
  have hind (b : ℝ) (x : Space 1) : rods b x = 0 ∨ rods b x = 1 := by
    unfold rods
    split <;> simp
  refine ⟨_,g,hf,hg,hfm,hmass,hind _,?_,?_,?_⟩
  · intro x
    rcases hgi x with e|e
    · rw [e]
      exact hind _ _
    exact .inr e
  · refine (distance hf hg hr (shorter (sub_le_self _ hH.le)) hge).trans ?_
    rw [hmass,hfm,hrm]
    unfold c
    linarith
  rw [hfr]
  linarith only [(Real.log_lt_iff_lt_exp (radius_pos hg)).mpr hgr]

end Variation.Optimum

/-- Sharp fixed-mass modulus for pure exclusions. -/
theorem sharpExclusions {a b : ℝ} (ha : a < 3/2) (hb : 0 < b) :
    ∃ f g : Space 1 → ℝ, Repulsive f ∧ Repulsive g ∧ mass f = 1 ∧ mass g = 1 ∧
      (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, g x = 0 ∨ g x = 1) ∧
      ∃ q ∈ Set.Ioo (0:ℝ) b, (∫ x, |g x - f x|) ≤ q^3 ∧
        a*q^2 < Real.log (radius f) - Real.log (radius g) := by
  have h : 0 < min b (min (1/2) ((3/2-a)/2)) :=
    lt_min hb (lt_min (by norm_num) (half_pos (sub_pos.mpr ha)))
  obtain ⟨q,hq,hu⟩ := exists_between h
  obtain ⟨hqb,hq'⟩ := lt_min_iff.mp hu
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp hq'
  have ha' : a*q^2 < 3/2*q^2 - 2*q^3 := by
    linarith only [mul_lt_mul_of_pos_right hq₂ (pow_pos hq 2)]
  obtain ⟨f,g,hf,hg,hm,hm',hi,hj,hd,hl⟩ := Variation.Optimum.realize hq hq₁ ha'
  exact ⟨f,g,hf,hg,hm,hm',hi,hj,q,⟨hq,hqb⟩,hd,hl⟩

/-- The constant and exponent are sharp already in one dimension and at arbitrarily short scales. -/
theorem sharpHolder {a b : ℝ} (ha : a < 3/2) (hb : 0 < b) :
    ∃ f g : Space 1 → ℝ, Repulsive f ∧ Repulsive g ∧ mass f = 1 ∧ mass g = 1 ∧
      ∃ q ∈ Set.Ioo (0:ℝ) b, (∫ x, |g x - f x|) ≤ q^3 ∧
        a*q^2 < Real.log (radius f) - Real.log (radius g) := by
  obtain ⟨f,g,hf,hg,hm,hm',_,_,ht⟩ := sharpExclusions ha hb
  exact ⟨f,g,hf,hg,hm,hm',ht⟩

end
end MayerRatios
