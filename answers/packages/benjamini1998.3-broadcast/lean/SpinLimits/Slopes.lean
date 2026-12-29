module

public import SpinLimits.Blocks

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace SpinLimits



/-- The positive and negative meshes approach zero without meeting it. See `lem:zoom`. -/
theorem zoom (b : ℝ) (hb : 1 < b) :
    Tendsto (mesh b) atTop (𝓝[≠] (0:ℝ)) ∧
    Tendsto (fun n => -mesh b n) atTop (𝓝[≠] (0:ℝ)) := by
  have hb' : 0 < b := by linarith
  have ht : Tendsto (mesh b) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ 1/b by positivity) ((div_lt_one hb').mpr hb)
    change Tendsto (fun n : ℕ => (1/b)^(n+2)) atTop (𝓝 0)
    simpa only [pow_add, zero_mul] using h.mul_const ((1/b)^2)
  have hp (n : ℕ) : 0 < mesh b n := by unfold mesh; positivity
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hp n).ne'⟩,
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.neg,
      Eventually.of_forall fun n => neg_ne_zero.mpr (hp n).ne'⟩⟩

/-- At a differentiability point both one-sided mesh slopes have the same limit. See `lem:quotients`. -/
theorem quotients (F : ℝ → ℝ) (b : ℝ) (hb : 1 < b) (hf : DifferentiableAt ℝ F 1) :
    Tendsto (fun n => rightQ F (mesh b n)) atTop (𝓝 (deriv F 1)) ∧
    Tendsto (fun n => leftQ F (mesh b n)) atTop (𝓝 (deriv F 1)) := by
  have ht := hf.hasDerivAt.tendsto_slope_zero
  obtain ⟨hp, hn⟩ := zoom b hb
  constructor
  · simpa only [Function.comp_def, rightQ, div_eq_inv_mul, smul_eq_mul] using ht.comp hp
  simpa only [Function.comp_def, leftQ, div_eq_inv_mul, smul_eq_mul, sub_eq_add_neg] using ht.comp hn

/-- Concentration of increments on the geometric mesh excludes differentiability. See `lem:cylinders`. -/
theorem cylinders (F : ℝ → ℝ) (h : Concentrated F) :
    ¬ DifferentiableAt ℝ F 1 := by
  intro hf
  obtain ⟨b,l,A,hl,hb,hA,hc⟩ := h
  have hb' : 1 < b := lt_trans hl hb
  have hl' : 0 < l := by linarith
  have hb₀ : 0 < b := by linarith
  obtain ⟨hp, hn⟩ := quotients F b hb' hf
  let C := deriv F 1 + deriv F 1 + 1
  have small := (hp.add hn).eventually_lt_const (show deriv F 1 + deriv F 1 < C by
    unfold C; linarith)
  have large := (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < b/l from (one_lt_div hl').mpr hb)).eventually
    (eventually_gt_atTop (C/A))
  obtain ⟨n,hs,hlg⟩ := (small.and large).exists
  have hbase : 0 < mesh b n := by unfold mesh; positivity
  have hratio : mesh l n / mesh b n = (b/l)^(n+2) := by
    unfold mesh
    rw [← div_pow, one_div, one_div, inv_div_inv]
  have hbig : C/A < mesh l n / mesh b n := by
    rw [hratio]
    exact lt_of_lt_of_le hlg (pow_le_pow_right₀ ((one_lt_div hl').mpr hb).le (by omega))
  have hlow : C * mesh b n < A * mesh l n := by
    rw [div_lt_div_iff₀ hA hbase] at hbig
    linarith
  change rightQ F (mesh b n) + leftQ F (mesh b n) < C at hs
  rw [rightQ, leftQ, div_neg, ← sub_eq_add_neg, ← sub_div, div_lt_iff₀ hbase] at hs
  linarith [hc n]

/-- The slope jump of an affine function plus a hinge is its hinge coefficient. See `lem:hinge`. -/
theorem hinge (F : ℝ → ℝ) (A B C h : ℝ) (hh : 0 < h)
    (hf : ∀ t ∈ Set.Icc (1-h) (1+h), F t = A + B*t + C*max (1-t) 0) :
    rightQ F h - leftQ F h = C := by
  unfold rightQ leftQ
  rw [hf (1+h) ⟨by linarith, le_rfl⟩, hf 1 ⟨by linarith, by linarith⟩,
    hf (1-h) ⟨le_rfl, by linarith⟩,
    max_eq_right (by linarith : 1-(1+h) ≤ 0), max_eq_right (by linarith : (1:ℝ)-1 ≤ 0),
    max_eq_left (by linarith : 0 ≤ 1-(1-h))]
  field_simp
  ring

/-- A persistent positive slope jump excludes differentiability. See `lem:kink`. -/
theorem kink (F : ℝ → ℝ) (h : Corner F) :
    ¬ DifferentiableAt ℝ F 1 := by
  intro hf
  obtain ⟨b,A,hb,hA,hc⟩ := h
  obtain ⟨hp, hn⟩ := quotients F b hb hf
  obtain ⟨n, hn'⟩ := ((hp.sub hn).eventually_lt_const
    (show deriv F 1 - deriv F 1 < A by linarith)).exists
  exact (not_lt_of_ge (hc n)) hn'

end SpinLimits
