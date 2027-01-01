module

public import ReceiverTest.ColumnCharge
public import ReceiverTest.ColumnIncrement

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

private lemma exchange_error {d : ℝ} (hd : 0 < d) (s u v : ℝ) :
    |extendedRem d (s+u) - extendedRem d (s+v) - extendedSlope d s*(u-v)| ≤
      4/d^2*((1+|s|)*charge u v) := by
  apply le_trans (linear_error hd s u v)
  let a := |u|+|v|
  have ha : 0 ≤ a := by unfold a; positivity
  have he : (|s|+a)*a ≤ (1+|s|)*(1+a)^2 :=
    mul_le_mul (by nlinarith [mul_nonneg (abs_nonneg s) ha] : |s|+a ≤ (1+|s|)*(1+a))
      (by linarith : a ≤ 1+a) ha (by positivity) |>.trans_eq (by ring)
  calc
    _ = 4/d^2*((|s|+a)*a*|u-v|) := by unfold a;ring
    _ ≤ 4/d^2*((1+|s|)*(1+a)^2*|u-v|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg _)) (by positivity)
    _ = _ := by unfold charge a;ring

def exchangeFactor (C : ℝ) := 8*(1+budget C)*width C^3

variable {n : ℕ} {x : Fin n → ℝ} {b C r : ℝ}

private lemma supports_charge (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) :
    supports (block i j) (fun w => charge (input x b i j w) (poissonInput x i j w)) := by
  intro w w' he
  obtain ⟨h₁,h₂⟩ := block_eq he x b
  simp only [input,poissonInput,h₁,h₂]

private lemma supports_difference (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) :
    supports (block i j) (fun w => input x b i j w - poissonInput x i j w) := by
  intro w w' he
  obtain ⟨h₁,h₂⟩ := block_eq he x b
  simp only [input,poissonInput,h₁,h₂]

namespace Control

variable (h : Control x b C r)
include h

lemma slope_integrable (j : Fin n) (s t : Finset (Fin n)) :
    Integrable (fun w => extendedSlope (∑ i, x i) (mixed x b j s t w)) (experiment x b) := by
  have hm := ((h.mixed_exp j s t).moment h.rpos 2).scale (4/(∑ i, x i)^2) (by positivity)
  refine (hm.absolute ?_).1
  intro w
  rw [sq_abs]
  exact (slope_bound h.dpos _).trans_eq (by ring)

lemma linear_mean (i j : Fin n) (s : Finset (Fin n)) :
    let S := mixed x b j s (univ.erase i)
    let L := fun w => extendedSlope (∑ k, x k) (S w) * (input x b i j w - poissonInput x i j w)
    Integrable L (experiment x b) ∧ (∫ w, L w ∂experiment x b) = 0 := by
  intro S L
  have hs : supports (footprint j (univ.erase i)) (fun w => extendedSlope (∑ k, x k) (S w)) :=
    fun _ _ he => congrArg _ (supports_mixed j x b s _ _ _ he)
  have hi := hs.indep (supports_difference x b i j) (separate _ _ _ (notMem_erase _ _)).symm x b
  have h₁ := h.slope_integrable j s (univ.erase i)
  obtain ⟨h₂,h₃⟩ := h.centered_diff i j
  refine ⟨hi.integrable_mul h₁ h₂,?_⟩
  unfold L
  rw [hi.integral_fun_mul_eq_mul_integral h₁.aestronglyMeasurable h₂.aestronglyMeasurable,h₃,mul_zero]

lemma one_step (i j : Fin n) (s : Finset (Fin n)) :
    let S := mixed x b j s (univ.erase i)
    let d := ∑ k, x k
    let F := fun w => extendedRem d (S w + input x b i j w)
    let G := fun w => extendedRem d (S w + poissonInput x i j w)
    let L := fun w => extendedSlope d (S w) * (input x b i j w - poissonInput x i j w)
    |∫ w, F w - G w - L w ∂experiment x b| ≤
      exchangeFactor C / r^3 * localCost x C r i j := by
  intro S d F G L
  have hr := h.rpos
  have hk := budget_pos C
  have hs : supports (footprint j (univ.erase i)) (fun w => 1+|S w|) :=
    fun _ _ he => congrArg (fun z => 1+|z|) (supports_mixed j x b s _ _ _ he)
  have hi := hs.indep (supports_charge x b i j) (separate _ _ _ (notMem_erase _ _)).symm x b
  have h₁ : MeanBound (experiment x b) (fun w => 1+|S w|) ((1+budget C)*r) := by
    have hm := (h.mixed_exp j s (univ.erase i)).moment hr 1
    norm_num [Nat.factorial] at hm
    exact ((MeanBound.constant _ zero_le_one).add hm).relax (by linarith [h.hr])
  have hm := (h₁.multiply (h.charge_estimate i j) hi).scale (4/d^2) (by positivity)
  refine le_trans (hm.absolute (g := fun w => F w-G w-L w)
    (fun w => exchange_error h.dpos _ _ _)).2 ?_
  rw [show d=r^2 from h.total.symm]
  unfold exchangeFactor
  exact le_of_eq (by field_simp; ring)

end Control

end ColumnCenter

end ReceiverTest
