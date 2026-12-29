module

public import LatticeSeries.Defs

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace LatticeSeries

variable {V : Type}

/-- Differentiation gives a triangular recurrence for the exponential coefficients. See `lem:recurrence`. -/
theorem recurrence (F : ℝ⟦X⟧) (s : ℝ) (hf : constantCoeff F = 0) (n : ℕ) :
    ((n:ℝ)+1) * coeff (n+1) (series F s) =
      s * ∑ j ∈ range (n+1), (((j:ℝ)+1) * coeff (j+1) F) * coeff (n-j) (series F s) := by
  have h : HasSubst (C s * F) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (C s * F) = 0
    rw [map_mul,hf,mul_zero])
  have d : derivative (series F s) = C s * (derivative F * series F s) := by
    unfold series
    rw [derivative_subst h,derivative_exp,Derivation.leibniz,derivative_C]
    simp only [smul_eq_mul]
    ring
  rw [mul_comm,←coeff_derivative,d,coeff_C_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (derivative F) * coeff j (series F s))]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [coeff_derivative,mul_comm (coeff _ _)]

/-- A finite exploration with small expected frontier bounds a truncated mean. See `lem:frontier`. -/
theorem frontier (J : Finset ℕ) (w size extra bound : ℕ → ℝ) (b : ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i)
    (hb : ∀ i ∈ J, extra i ≤ bound i * b)
    (he : b = ∑ i ∈ J, w i * (size i + extra i))
    (hr : (∑ i ∈ J, w i * bound i) < 1) :
    b ≤ (∑ i ∈ J, w i * size i) / (1 - ∑ i ∈ J, w i * bound i) := by
  have h : b ≤ ∑ i ∈ J, w i * (size i + bound i * b) := by
    refine he.le.trans (sum_le_sum ?_)
    intro i hi
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hb i hi) _) (hw i hi)
  simp only [mul_add,←mul_assoc,sum_add_distrib,←sum_mul] at h
  apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
  linarith

/-- The truncated crossing and its frontier correction enclose the true threshold. See `thm:bracket`. -/
theorem bracket (f e : ℝ → ℝ) (s l r d : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hl : l ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      x ≤ y → d * (y-x) ≤ f y - f x) (he : MonotoneOn e (Set.Icc (0:ℝ) 1))
    (hmin : f s ≤ 1) (hmax : 1 ≤ f s + e s)
    (hleft : f l + e l = 1) (hright : f r = 1) :
    l ≤ s ∧ s ≤ r ∧ d * (r-l) ≤ e l := by
  have h₁ : l ≤ s := by
    by_contra! hs'
    have e' := he hs hl hs'.le
    have b := h s hs l hl hs'.le
    nlinarith [mul_pos hd (sub_pos.mpr hs')]
  have h₂ : s ≤ r := by
    by_contra! hr'
    have b := h r hr s hs hr'.le
    nlinarith [mul_pos hd (sub_pos.mpr hr')]
  exact ⟨h₁,h₂,by linarith [h l hl r hr (h₁.trans h₂)]⟩

end LatticeSeries
