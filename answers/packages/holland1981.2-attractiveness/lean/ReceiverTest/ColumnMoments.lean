module

public import ReceiverTest.ColumnCutoff
public import ReceiverTest.ColumnVariance

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching
open scoped ProbabilityTheory

def meanFactor (C : ℝ) := exchangeFactor C*costFactor C + 288*budget C

def finalFactor (C : ℝ) := 9 + varianceFactor C + meanFactor C^2

variable {n : ℕ} {x : Fin n → ℝ} {b C r : ℝ}

lemma variance_factor_nonneg (hC : 1 ≤ C) : 0 ≤ varianceFactor C := by
  have hp := budget_pos C
  have hc : 0 < C := by linarith
  unfold varianceFactor diagonalFactor jumpFactor rateFactor
  positivity

lemma final_pos (hC : 1 ≤ C) : 0 < finalFactor C := by
  unfold finalFactor
  linarith [variance_factor_nonneg hC,sq_nonneg (meanFactor C)]

private lemma square_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hx : MemLp X 2 P) (a : ℝ) :
    (∫ w, (X w-a)^2 ∂P) = Var[X;P] + ((∫ w, X w ∂P)-a)^2 := by
  have hm : MemLp (fun w => X w-a) 2 P := hx.sub (memLp_const a)
  have h := variance_eq_sub hm
  rw [variance_sub_const hx.aestronglyMeasurable,integral_sub (hx.integrable (by norm_num))
    (integrable_const _),integral_const,probReal_univ,one_smul] at h
  simp only [Pi.pow_apply] at h
  linarith

namespace Control

variable (h : Control x b C r)
include h

lemma mean_bound (hl : 4*Real.log n ≤ r) :
    |(∫ w, (∑ j, columnValue x b j) w ∂experiment x b) -
      n*(phi (∑ i, x i)-1)| ≤ meanFactor C*r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  let a := phi (∑ i, x i)-1
  have he (j : Fin n) : |(∫ w, columnValue x b j w ∂experiment x b)-a| ≤ meanFactor C*r/n := by
    refine (abs_sub_le _ (∫ w, mixtureValue x b j ∅ w ∂experiment x b) _).trans ?_
    exact (add_le_add (h.full_exchange j) (h.poisson_bias hl j)).trans_eq
      (by unfold meanFactor;ring)
  have hs := sum_le_sum (s := univ) (fun j _ => he j)
  have hb := (abs_sum_le_sum_abs _ _).trans hs
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne'] at hb
  simp only [Finset.sum_apply]
  rw [integral_finsetSum univ (fun j _ => (h.column_mem j).integrable (by norm_num))]
  exact hb

lemma intermediate (hl : 4*Real.log n ≤ r) (ht : r^3 ≤ (n:ℝ)) :
    (∫ w, ((∑ j, columnValue x b j) w - n*(phi (∑ i, x i)-1))^2 ∂experiment x b)
      ≤ finalFactor C*n/r := by
  have hi : MemLp (∑ j, columnValue x b j) 2 (experiment x b) :=
    memLp_finsetSum' univ (fun j _ => h.column_mem j)
  have he := h.mean_bound hl
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₁
  rw [square_mean hi]
  refine (add_le_add h.variance_bound h₁).trans ?_
  have hr := h.rpos
  have hv := variance_factor_nonneg h.hc
  have h₂ : varianceFactor C*n/r^2 ≤ varianceFactor C*n/r :=
    div_le_div_of_nonneg_left (by positivity) hr (le_self_pow₀ h.hr (by norm_num))
  have h₃ : (meanFactor C*r)^2 ≤ meanFactor C^2*n/r := by
    rw [le_div_iff₀ hr]
    exact le_trans (le_of_eq (by ring :
      (meanFactor C*r)^2*r = meanFactor C^2*r^3)) (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  refine (add_le_add h₂ h₃).trans ?_
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold finalFactor; linarith)
    (Nat.cast_nonneg _)) hr.le

lemma high_bias (ht : (n:ℝ) ≤ r^3) :
    ((n:ℝ)*(phi (∑ i, x i)-1))^2 ≤ finalFactor C*n/r := by
  have hp := h.rpos
  let d := ∑ i, x i
  have hd : 1 ≤ d := (one_le_pow₀ h.hr).trans_eq h.total
  have hd' : 0 < d := h.dpos
  have h₁ : |phi d-1| ≤ 3/d := by
    have he := (poissonExpansion d hd').1
    refine (abs_sub_le _ (1+1/(6*d)) 1).trans ?_
    rw [show phi d - (1+1/(6*d)) = phi d-1-1/(6*d) by ring,add_sub_cancel_left,
      abs_of_pos (by positivity : 0 < 1/(6*d))]
    refine (add_le_add_left he _).trans ?_
    field_simp
    linarith
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (n:ℝ))).trans ?_
  rw [show d=r^2 from h.total.symm]
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hk : 9 ≤ finalFactor C := by
    unfold finalFactor
    linarith [variance_factor_nonneg h.hc,sq_nonneg (meanFactor C)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le 3)]

end Control

end ColumnCenter

end ReceiverTest
