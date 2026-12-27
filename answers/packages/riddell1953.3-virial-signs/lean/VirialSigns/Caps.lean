module

public import VirialSigns.Bounds

/-! Reciprocal multiplicities on a marked cap pair and the exterior comparison. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

/-- Use the two reciprocal marking weights together. -/
theorem cap_bound (q u v w : ℝ) (hu : u ≤ p) (hv : v ≤ p)
    (hw : 0 ≤ w) (hwu : w ≤ u) (hwv : w ≤ v) :
    capWeight (u-w) (v-w) (q-u-v+w) + τ*(q-u-v+w) ≤
      q^2 - (u*(q-u/2)+v*(q-v/2)) + τ*(q-(u+v)/2) := by
  let t := min u v
  have h : w ≤ t := le_min hwu hwv
  have h₀ : 0 ≤ τ - (u+v-t-w)/6 := by
    unfold p at hu hv
    unfold τ
    linarith only [hu,hv,h,hw]
  calc
    _ ≤ capWeight (u-t) (v-t) (q-u-v+t) + τ*(q-u-v+t) := by
      unfold capWeight
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) h₀]
    _ ≤ _ := by
      have h₁ : 0 ≤ τ := by norm_num [τ]
      unfold capWeight
      rcases le_total u v with h | h
      · dsimp [t]
        rw [min_eq_left h]
        nlinarith only [sq_nonneg (u-v), mul_nonneg (sub_nonneg.mpr h) h₁]
      · dsimp [t]
        rw [min_eq_right h]
        nlinarith only [sq_nonneg (u-v), mul_nonneg (sub_nonneg.mpr h) h₁]

/-- Lower bound on the gap from the close and separated pair counts. -/
theorem exterior_gap (a b l h c da db ma mb ml mu : ℝ)
    (hh : h = a + b - l) (ha : ma = a^2 - da) (hb : mb = b^2 - db)
    (hl : l^2 - db ≤ ml) (hu : mu = ma+mb-ml+2*c) :
    2*((a-l)*(b-l)-c) ≤ h^2 - da - mu := by
  rw [hh,hu,ha,hb]
  linarith only [hl]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem cap_integral (ν : Measure α) [IsFiniteMeasure ν] (f : Caps α)
    (hq : BM f.q) (hu : BM f.u) (hv : BM f.v) (hw : BM f.w)
    (h : ∀ x, f.u x ≤ p ∧ f.v x ≤ p ∧ 0 ≤ f.w x ∧ f.w x ≤ f.u x ∧ f.w x ≤ f.v x) :
    (∫ x, f.weight x ∂ν) + τ * (∫ x, f.outside x ∂ν) ≤
      (∫ x, f.q x ^ 2 ∂ν) - 2 * (∫ x, f.gain x ∂ν) +
        τ * ((∫ x, f.q x ∂ν) - (∫ x, f.mean x ∂ν)) := by
  have ho : BM f.outside := ((hq.sub hu).sub hv).add hw
  have ha := hu.sub hw
  have hb := hv.sub hw
  have ht : BM f.weight := by
    unfold Caps.weight capWeight
    simp only [div_eq_mul_inv]
    exact ((ho.sq.add (ho.mul (ha.add hb))).add
      ((ha.sq.add hb.sq).mul (BM.const _))).add ((ha.mul hb).mul (BM.const _))
  have hm : BM f.mean := by
    unfold Caps.mean
    simp only [div_eq_mul_inv]
    exact (hu.add hv).mul (BM.const _)
  have hg : BM f.gain := by
    unfold Caps.gain
    simp only [div_eq_mul_inv]
    exact ((hu.mul (hq.sub (hu.mul (BM.const _)))).add
      (hv.mul (hq.sub (hv.mul (BM.const _))))).mul (BM.const _)
  have hl := ht.add ((BM.const τ).mul ho)
  have hr := hq.sq.sub ((BM.const 2).mul hg)
  have hs := (BM.const τ).mul (hq.sub hm)
  have ba : (∫ x, f.weight x + τ * f.outside x ∂ν) ≤
      (∫ x, f.q x ^ 2 - 2*f.gain x + τ*(f.q x - f.mean x) ∂ν) := by
    apply integral_mono hl.int (hr.add hs).int
    intro x
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h x
    change f.weight x + τ*f.outside x ≤ f.q x^2 - 2*f.gain x + τ*(f.q x - f.mean x)
    unfold Caps.gain Caps.weight Caps.outside Caps.mean
    linarith only [cap_bound (f.q x) (f.u x) (f.v x) (f.w x) h₁ h₂ h₃ h₄ h₅]
  rw [integral_add ht.int (ho.int.const_mul _), integral_add hr.int hs.int,
    integral_sub hq.sq.int (hg.int.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub hq.int hm.int] at ba
  exact ba

theorem exterior_integral (μ : Measure β) [IsFiniteMeasure μ] (f : Exterior β)
    (hh : BM f.h) (ha : BM f.available) (hc : BM f.c) (hg : BM f.gap)
    (h : ∀ x, 0 ≤ f.h x ∧ 0 ≤ f.c x ∧ f.c x ≤ f.available x ∧
      2*(f.available x - f.c x) ≤ f.gap x) :
    2*clipped μ f - 2*τ*(∫ x, f.c x ∂μ) ≤ ∫ x, f.h x * f.gap x ∂μ := by
  have h₀ : 0 ≤ τ := by norm_num [τ]
  have ht : BM (fun x => min (f.h x) τ) :=
    BM.bounded (hh.1.min measurable_const) (fun x =>
      ⟨le_min (h x).1 h₀, (min_le_right _ _).trans (by norm_num [τ])⟩)
  have hl := (BM.const 2).mul (ht.mul ha)
  have hs := (BM.const (2*τ)).mul hc
  have c : (∫ x, 2*(min (f.h x) τ * f.available x) - 2*τ*f.c x ∂μ) ≤
      ∫ x, f.h x * f.gap x ∂μ := by
    apply integral_mono (hl.sub hs).int (hh.mul hg).int
    intro x
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h x
    change 2*(min (f.h x) τ * f.available x) - 2*τ*f.c x ≤ f.h x * f.gap x
    linarith only [mul_le_mul_of_nonneg_left h₄ h₁,
      mul_le_mul_of_nonneg_right (min_le_left (f.h x) τ) (sub_nonneg.mpr h₃),
      mul_le_mul_of_nonneg_right (min_le_right (f.h x) τ) h₂]
  rw [integral_sub hl.int hs.int,integral_const_mul,integral_const_mul] at c
  exact c

/-- The compensation lemma, with overlap volumes represented by measurable
fields and the transfer of the outside mass as an explicit Fubini identity. -/
theorem coupled_integrals (ν : Measure α) [IsFiniteMeasure ν]
    (μ : Measure β) [IsFiniteMeasure μ] (f : Caps α) (g : Exterior β)
    (hq : BM f.q) (hu : BM f.u) (hv : BM f.v) (hw : BM f.w)
    (hf : ∀ x, f.u x ≤ p ∧ f.v x ≤ p ∧ 0 ≤ f.w x ∧ f.w x ≤ f.u x ∧ f.w x ≤ f.v x)
    (hh : BM g.h) (ha : BM g.available) (hc : BM g.c) (hg : BM g.gap)
    (he : ∀ x, 0 ≤ g.h x ∧ 0 ≤ g.c x ∧ g.c x ≤ g.available x ∧
      2*(g.available x - g.c x) ≤ g.gap x)
    (htransfer : (∫ x, g.c x ∂μ) = ∫ x, f.outside x ∂ν)
    (dM dS E K₀ : ℝ)
    (hdiff : dM = dS + E - ∫ x, g.h x * g.gap x ∂μ)
    (hclique : K₀ ≤ 12 * ∫ x, f.weight x ∂ν) :
    12*dM + 2*K₀ ≤ 12*dS + 12*E - 24*clipped μ g +
      24*((∫ x, f.q x^2 ∂ν) - 2*(∫ x, f.gain x ∂ν) +
        τ*((∫ x, f.q x ∂ν) - (∫ x, f.mean x ∂ν))) := by
  have hi := exterior_integral μ g hh ha hc hg he
  rw [htransfer] at hi
  linarith only [hdiff,hclique,hi,cap_integral ν f hq hu hv hw hf]

end

end VirialSigns
