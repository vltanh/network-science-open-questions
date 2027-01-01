module

public import Broom.Spectral
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
open Finset
noncomputable section

namespace Broom

open Set

lemma rayOrder {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (hb : b < 1) :
    b+1/b ≤ a+1/a := by
  have pos := ha.trans_le h
  have p : 0 ≤ (b-a)*(1-a*b) := by
    have z := mul_lt_of_lt_one_right ha hb
    exact mul_nonneg (sub_nonneg.mpr h) (by linarith)
  field_simp
  linarith

private def finiteRay (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => q * (1 + finiteRay q j)

private lemma finiteRayOrder {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (j : ℕ) :
    0 ≤ finiteRay a j ∧ finiteRay a j ≤ finiteRay b j := by
  induction j with
  | zero => simp [finiteRay]
  | succ j ih =>
    rw [finiteRay, finiteRay]
    exact ⟨mul_nonneg ha.le (by linarith [ih.1]),
      mul_le_mul h (by linarith [ih.2]) (by linarith [ih.1]) (ha.le.trans h)⟩

private lemma finiteRaySum {q : ℝ} (hu : q < 1) (j : ℕ) :
    q/(1-q) = finiteRay q j + q^(j+1)/(1-q) := by
  have p : 0 < 1-q := sub_pos.mpr hu
  induction j with
  | zero => simp [finiteRay]
  | succ j ih =>
    rw [finiteRay]
    field_simp at ih ⊢
    linarith [congrArg (fun z => q*z) ih, pow_succ q (j+1)]

private lemma firstGapOrder {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (hb : b < 1) (j : ℕ) :
    a - pathRatio (a+1/a) j ≤ b - pathRatio (b+1/b) j := by
  have ha' := h.trans_lt hb
  have hb' := ha.trans_le h
  have low := (rayX hb' hb).le
  have high := (rayX ha ha').le
  induction j with
  | zero => simpa [pathRatio] using h
  | succ j ih =>
    rw [rayGapStep ha ha', rayGapStep hb' hb]
    have r := (pathAntitone (j+1)).1 low high (rayOrder ha h hb)
    exact mul_le_mul (mul_le_mul h r (ratioBounds high _).1 hb'.le) ih
      (sub_nonneg.mpr (ratioBelowRay ha ha' j).le)
      (mul_nonneg hb'.le (ratioBounds low _).1)

private lemma rayMassGap {q : ℝ} (j : ℕ) :
    finiteRay q (j+1) - pathMass (q+1/q) (j+1) =
      (q - pathRatio (q+1/q) (j+1)) * (1+finiteRay q j) +
      pathRatio (q+1/q) (j+1) * (finiteRay q j - pathMass (q+1/q) j) := by
  rw [finiteRay, pathMass]
  ring

private lemma massGapOrder {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (hb : b < 1) (j : ℕ) :
    0 ≤ finiteRay a j - pathMass (a+1/a) j ∧
    finiteRay a j - pathMass (a+1/a) j ≤ finiteRay b j - pathMass (b+1/b) j := by
  have ha' := h.trans_lt hb
  have hb' := ha.trans_le h
  have low := (rayX hb' hb).le
  have high := (rayX ha ha').le
  induction j with
  | zero => simp [finiteRay, pathMass]
  | succ j ih =>
    rw [rayMassGap, rayMassGap]
    have r := (pathAntitone (j+1)).1 low high (rayOrder ha h hb)
    have ⟨p, o⟩ := finiteRayOrder ha h j
    have d : 0 ≤ 1 + finiteRay a j := by linarith
    exact ⟨add_nonneg
      (mul_nonneg (sub_nonneg.mpr (ratioBelowRay ha ha' _).le) d)
      (mul_nonneg (ratioBounds high _).1 ih.1),
      add_le_add
        (mul_le_mul (firstGapOrder ha h hb _) (by linarith) d
          (sub_nonneg.mpr (ratioBelowRay hb' hb _).le))
        (mul_le_mul r ih.2 ih.1 (ratioBounds low _).1)⟩

private def residual (j : ℕ) (q : ℝ) :=
  1+(q+1/q)+q^2/(1-q) - pathCost j (q+1/q) - q^(j+1)

private lemma residualSplit {q : ℝ} (hu : q < 1) (j : ℕ) :
    residual (j+1) q = q^(j+3)/(1-q) +
      (q - pathRatio (q+1/q) (j+1)) * finiteRay q j +
      pathRatio (q+1/q) (j+1) * (finiteRay q j - pathMass (q+1/q) j) := by
  rw [residual, pathCost, deepSucc]
  have d : 0 < 1-q := sub_pos.mpr hu
  have s := finiteRaySum hu j
  field_simp at s ⊢
  linarith [congrArg (fun z => q*z) s, pow_succ q (j+1), pow_succ q (j+2)]

private lemma residualOrder (j : ℕ) (hj : 1 ≤ j) :
    MonotoneOn (residual j) (Ioo 0 1) := by
  cases j with
  | zero => omega
  | succ j =>
    intro a ha b hb h
    rw [residualSplit ha.2, residualSplit hb.2]
    have low := (rayX hb.1 hb.2).le
    have high := (rayX ha.1 ha.2).le
    have r := (pathAntitone (j+1)).1 low high (rayOrder ha.1 h hb.2)
    have ⟨p, o⟩ := finiteRayOrder ha.1 h j
    have ⟨d, m⟩ := massGapOrder ha.1 h hb.2 j
    exact add_le_add
      (add_le_add
        (div_le_div₀ (pow_nonneg hb.1.le _) (pow_le_pow_left₀ ha.1.le h _)
          (sub_pos.mpr hb.2) (by linarith))
        (mul_le_mul (firstGapOrder ha.1 h hb.2 _) o p
          (sub_nonneg.mpr (ratioBelowRay hb.1 hb.2 _).le)))
      (mul_le_mul r m d (ratioBounds low _).1)


/-- The omitted depth gives the positive term in the derivative estimate for
every nonempty path. See `lem:derivative`. -/
theorem pathDerivative (q : ℝ) (hq : 0 < q) (hu : q < 1) (j : ℕ) (hj : 1 ≤ j) :
    (j+1 : ℝ)*q^(j+2) - (2*q-1)/(1-q)^2 ≤
      (1-q^2) * deriv (pathCost j) (q+1/q) := by
  have h : 0 ≤ deriv (residual j) q := by
    rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds hq hu)]
    exact (residualOrder j hj).derivWithin_nonneg
  have d := hasDerivAt_id' q
  have dd := sub_pos.mpr hu
  have dx := d.fun_add ((hasDerivAt_const q (1 : ℝ)).fun_div d hq.ne')
  have dg := (d.fun_pow 2).fun_div (d.const_sub 1) dd.ne'
  have dc := (costDifferentiable (rayX hq hu).le j).hasDerivAt.comp q dx
  have dr := (((dx.const_add 1).fun_add dg).fun_sub dc).fun_sub (d.fun_pow (j+1))
  simp only [Function.comp_apply] at dr
  unfold residual at h
  rw [dr.deriv] at h
  norm_num at h
  field_simp at h ⊢
  rw [pow_add]
  linarith

end Broom
