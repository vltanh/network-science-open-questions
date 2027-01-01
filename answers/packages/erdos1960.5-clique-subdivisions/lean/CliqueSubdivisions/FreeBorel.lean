module

public import CliqueSubdivisions.FreeRenewal

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Free

open Real

def treeRate (w : ℝ) (t : ℕ) := borel 1 t 1 / w

lemma forest_step {w : ℝ} (hw : 0 < w) (b : ℕ) :
    (b+1:ℝ) * freeTerm w (arg w 1) (b+1) =
      ∑ t ∈ range (b+1), treeRate w t * freeTerm w (arg w 1) (b-t) := by
  have h₀ : (b+1:ℝ) * freeTerm w (arg w 1) (b+1) =
      arg w 1 * (freeWeight w (1+b) 1 * arg w 1^b / b.factorial) := by
    rw [freeTerm, free_mark, Nat.add_comm 1 b, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  rw [h₀, normalized_free hw, Nat.cast_one, one_mul,
    ← mul_assoc, show arg w 1 * exp 1 = 1/w by rw [arg, exp_neg]; field_simp,
    mul_sum]
  apply sum_congr rfl
  intro t _
  rw [treeRate]
  ring

def coordinate (y : ℝ) := arg 1 y * exp 1
def speed (y : ℝ) := (1-y) * exp (-y) * exp 1

lemma coordinate_deriv (y : ℝ) : HasDerivAt coordinate (speed y) y := by
  have h := (arg_deriv 1 y).mul_const (exp 1)
  rw [div_one] at h
  exact h

lemma rate_scale (w y : ℝ) (t : ℕ) :
    treeRate w t * (coordinate y)^t * speed y = borel 1 t y * ((1-y)/w) := by
  rw [treeRate, coordinate, arg, speed, borel, borel, div_one,
    ← mul_div_right_comm]
  simp only [Nat.cast_one, one_mul, neg_mul, mul_one]
  rw [mul_pow (y * exp (-y)), exp_neg 1, inv_pow]
  by_cases hw : w = 0
  · simp [hw]
  field_simp

lemma potential_bound {w : ℝ} (hw : 0 < w) (B : ℕ) :
    potential (treeRate w) B 1 ≤ pure w 1 := by
  let f (y : ℝ) := potential (treeRate w) B (coordinate y) - pure w y
  have hf (y : ℝ) : HasDerivAt f
      (logSlope (treeRate w) B (coordinate y) * speed y - (1-y)/w) y :=
    ((potential_deriv (treeRate w) B (coordinate y)).comp y
      (coordinate_deriv y)).sub (pure_deriv w y)
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
    intro y hy
    obtain ⟨hy,hy'⟩ := interior_subset hy
    rw [(hf y).deriv,sub_nonpos,logSlope,sum_mul]
    simp_rw [rate_scale]
    rw [← sum_mul]
    exact mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hy') hw.le)
      ((sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ B))
        (fun i _ _ => borel_nonneg hy 1 i)).trans (borel_sum hy 1 B))
  have h₀ : f 0 = 0 := by simp [f, potential,coordinate,arg,pure]
  have h₁ : coordinate 1 = 1 := by
    rw [coordinate,arg,one_mul,div_one,exp_neg,inv_mul_cancel₀ (exp_pos _).ne']
  have he := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [h₀] at he
  unfold f at he
  rwa [h₁, sub_nonpos] at he

/-- Removing the harmonic polynomial of degree K from the tree exponent. -/
def residual (w : ℝ) (K t : ℕ) := treeRate w t - if t < K then 1 else 0
def harmonic (K : ℕ) := ∑ t ∈ range K, 1/(t+1:ℝ)

lemma potential_residual (w : ℝ) {K B : ℕ} (h : K ≤ B) :
    potential (residual w K) B 1 = potential (treeRate w) B 1 - harmonic K := by
  unfold potential residual harmonic
  simp_rw [one_pow, mul_one,sub_div,sum_sub_distrib]
  congr 1
  rw [← sum_subset (range_mono h)
    (f := fun i : ℕ => (if i < K then 1 else 0)/(i+1:ℝ)) (by
      intro i _ hi
      simp [show ¬ i < K by simpa using hi])]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]

lemma harmonic_exp (K : ℕ) : (K:ℝ) + 1 ≤ exp (harmonic K) := by
  induction K with
  | zero => simp [harmonic]
  | succ K ih =>
    have he := mul_le_mul ih (add_one_le_exp (1/(K+1:ℝ))) (by positivity) (exp_pos _).le
    rw [← exp_add] at he
    have hs : harmonic (K+1) = harmonic K + 1/(K+1:ℝ) := sum_range_succ _ _
    rw [hs]
    refine he.trans' ?_
    push_cast
    field_simp
    linarith

lemma bound_at_cutoff {w : ℝ} {K : ℕ} (hw : 0 < w)
    (hk : ∀ t, t < K → 1 ≤ treeRate w t) (b : ℕ) :
    freeTerm w (arg w 1) b * exp (-pure w 1) ≤ 1 / (K+1:ℝ) := by
  have hr (t : ℕ) : 0 ≤ residual w K t := by
    rw [residual]
    split
    · exact sub_nonneg.mpr (hk _ ‹_›)
    rw [sub_zero]
    exact div_nonneg (borel_nonneg zero_le_one _ _) hw.le
  have hd (t : ℕ) : treeRate w t ≤ residual w K t + 1 := by
    rw [residual]
    split <;> linarith
  have hf := coeff_compare hr hd
    (freeTerm_nonneg hw.le (show 0 ≤ arg w 1 by unfold arg; positivity))
    (by simp [freeTerm,freeWeight]) (forest_step hw) b
  have hg := (prefixSum_mono hr (le_max_left b K)).trans (prefixSum_bound hr _)
  rw [potential_residual w (le_max_right b K)] at hg
  calc
    _ ≤ exp (potential (treeRate w) (max b K) 1 - harmonic K) * exp (-pure w 1) :=
      mul_le_mul_of_nonneg_right (hf.trans hg) (exp_pos _).le
    _ ≤ exp (-harmonic K) := by
      rw [← exp_add,exp_le_exp]
      linarith only [potential_bound hw (max b K)]
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (harmonic_exp K)

end Free

end

end CliqueSubdivisions.Forest
