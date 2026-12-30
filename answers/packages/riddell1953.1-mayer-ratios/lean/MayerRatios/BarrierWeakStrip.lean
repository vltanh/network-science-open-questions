module

public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace MayerRatios.Barrier.Weak

open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

variable {h p x y : ℝ} {z s t : ℂ}

private lemma sin_ge (hy : 0 < y) (hπ : y < Real.pi) :
    y * Real.cos y ≤ Real.sin y := by
  let f := fun x : ℝ => Real.sin x - x*Real.cos x
  have hd (x : ℝ) : HasDerivAt f (x*Real.sin x) x := by
    have h := (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x))
    rwa [show Real.cos x - (1*Real.cos x + x*(-Real.sin x)) = x*Real.sin x by ring] at h
  have hm : MonotoneOn f (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    have h := interior_subset hx
    exact mul_nonneg h.1 (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  simpa [f] using hm ⟨le_rfl,Real.pi_pos.le⟩ ⟨hy.le,hπ.le⟩ hy.le

private lemma strip_width (hy : 0 < y) (hπ : y < Real.pi)
    (hi : 0 < x * Real.sin y + y * Real.cos y) :
    1 ≤ (Real.pi-y) * (1+max x 0) := by
  have h₀ := le_max_right x (0:ℝ)
  have hd := sub_pos.mpr hπ
  rcases le_or_gt 1 (Real.pi-y) with h|h
  · exact one_le_mul_of_one_le_of_one_le h (by linarith)
  have hy' : 2 < y := by linarith [Real.pi_gt_three]
  have hc : 1/2 ≤ -Real.cos y := by
    rw [← Real.cos_pi_sub]
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := Real.pi-y),hd,h]
  have hs : Real.sin y ≤ Real.pi-y := by
    simpa using Real.sin_le hd.le
  have ht := mul_le_mul (le_max_left x 0) hs
    (Real.sin_pos_of_pos_of_lt_pi hy hπ).le h₀
  linarith only [hi,ht,hd,mul_le_mul (show (2:ℝ) ≤ y from hy'.le) hc
    (show (0:ℝ) ≤ 1/2 by norm_num) hy.le]

/-- The strip root lies to the right of −1 and stays away from the upper edge. -/
lemma strip (hy : 0 < s.im) (hπ : s.im < Real.pi)
    (hi : 0 < (s * Complex.exp s).im) :
    -1 < s.re ∧ 1 ≤ (Real.pi^2-s.im^2) * (1+max s.re 0) := by
  rw [Complex.mul_im,Complex.exp_im,Complex.exp_re] at hi
  have ht : 0 < s.re * Real.sin s.im + s.im * Real.cos s.im := by
    apply pos_of_mul_pos_right _ (Real.exp_pos s.re).le
    linarith only [hi]
  have hs := Real.sin_pos_of_pos_of_lt_pi hy hπ
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith only [sin_ge hy hπ,ht]) hs.le
  have hw := strip_width hy hπ ht
  rw [sq_sub_sq,mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hw

def weight (h x : ℝ) := Real.exp (-h*x) * (x^2 + Real.pi^2) * (1 + max x 0)

private lemma weight_limit (hh : 0 < h) : Tendsto (weight h) atTop (𝓝 0) := by
  have hp (n : ℕ) : Tendsto (fun x : ℝ => x^n * Real.exp (-h*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n h hh
  have hl := ((hp 3).add (hp 2)).add (((hp 1).add (hp 0)).const_mul (Real.pi^2))
  simp only [zero_add,mul_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [weight,max_eq_left hx]
  ring

private lemma weight_bound (hh : 0 < h) :
    ∃ C : ℝ, ∀ x : ℝ, -1 < x → weight h x ≤ C := by
  have he := (weight_limit hh).eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  have hc : Continuous (weight h) := by unfold weight; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -1) (b := M)).bddAbove_image hc.continuousOn
  refine ⟨max 1 C,fun x hx => ?_⟩
  rcases le_total M x with hmx | hxm
  · exact (hM x hmx).le.trans (le_max_left _ _)
  have hmem : x ∈ Set.Icc (-1) M := ⟨hx.le,hxm⟩
  exact (hC (Set.mem_image_of_mem _ hmem)).trans (le_max_right _ _)

/-- Coefficient of the longer jump after factoring out the common exponential. -/
def second (h p x : ℝ) := (1-p) * Real.exp (-h*x)

structure Small (h p : ℝ) : Prop where
  lower : 3/4 < p
  upper : p ≤ 1
  bound : ∀ x : ℝ, -1 < x → second h p x ≤ 1/4
  gap : ∀ x : ℝ, -1 < x →
    16*second h p x*(x^2+Real.pi^2)*(1+max x 0) < 1

lemma small (hh : 0 < h) : ∀ᶠ p : ℝ in 𝓝[≤] (1:ℝ), Small h p := by
  obtain ⟨C,hC⟩ := weight_bound hh
  have he : ∀ᶠ p : ℝ in 𝓝 (1:ℝ),
      (1-p)*Real.exp h < 1/4 ∧ 16*(1-p)*C < 1 := by
    have h₁ : Continuous (fun p : ℝ => (1-p)*Real.exp h) := by fun_prop
    have h₂ : Continuous (fun p : ℝ => 16*(1-p)*C) := by fun_prop
    exact ((h₁.tendsto 1).eventually (eventually_lt_nhds (by norm_num))).and
      ((h₂.tendsto 1).eventually (eventually_lt_nhds (by norm_num)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds (by norm_num : (3:ℝ)/4 < 1)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with p hp h₁ h₂
  change p ≤ 1 at h₂
  have hn := sub_nonneg.mpr h₂
  refine ⟨h₁,h₂,?_,?_⟩
  · intro x hx
    have hle : -h*x ≤ h := by nlinarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hn).trans hp.1.le
  intro x hx
  have hl := (mul_le_mul_of_nonneg_left (hC x hx) (show 0 ≤ 16*(1-p) by positivity)).trans_lt hp.2
  unfold second
  unfold weight at hl
  linarith only [hl]

end
end MayerRatios.Barrier.Weak
