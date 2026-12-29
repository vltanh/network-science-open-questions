module

public import EdgeOrders.SwitchCount
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Pairing

variable {V : Type} [LinearOrder V] [ft : Fintype V] {j : V → ℕ} {q : ℕ}

/-- Generating polynomial of the support deficiency in the pairing model. -/
def series (j : V → ℕ) (q : ℕ) (t : ℝ) : ℝ := ∑ π : Layout j q, t ^ defect π

def slope (j : V → ℕ) (q : ℕ) (t : ℝ) : ℝ :=
  ∑ π : Layout j q, (defect π:ℝ) * t ^ (defect π - 1)

theorem series_deriv (j : V → ℕ) (q : ℕ) (t : ℝ) :
    HasDerivAt (series j q) (slope j q t) t :=
  HasDerivAt.fun_sum (A := fun π : Layout j q => fun r => r ^ defect π)
    (fun π _ => hasDerivAt_pow (defect π) t)

theorem series_at_zero (j : V → ℕ) (q : ℕ) :
    series j q 0 = ((full j q).card:ℝ) := by
  have h (π : Layout j q) : defect π = 0 ↔ (support π).card = q :=
    ⟨fun h => le_antisymm (support_le π) (Nat.sub_eq_zero_iff_le.mp h),
      fun h => by simp [defect, h]⟩
  simp only [series,zero_pow_eq,h,sum_boole,full]

theorem series_at_one (hj : ∑ v, j v = 2*q) :
    series j q 1 = (Nat.factorial (2*q):ℝ) := by
  simp only [series,one_pow,sum_const,card_univ,card_layout hj,nsmul_eq_mul,mul_one]

theorem slope_bound (D : ℕ) (M t : ℝ)
    (hd : ∀ v, j v ≤ D) (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*M*slope j q t ≤ (∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3))*series j q t := by
  let f (π : Layout j q) (x : Slot q) := if bad π x then t^(defect π - 1) else 0
  let g (π : Layout j q) (x y : Slot q) :=
    if touch π (label π (mate x)) (label π y) then t^defect π else 0
  have hf (π x) : 0 ≤ f π x := by unfold f; split <;> positivity
  have hg (π x y) : 0 ≤ g π x y := by unfold g; split <;> positivity
  have h := switch_estimate D M hd hb f g hf hg (by
    intro π x y h
    unfold f
    split
    · rename_i he
      unfold g
      rw [ite_eq_left (switched_back h he)]
      have hh := bad_decrease h he
      exact pow_le_pow_of_le_one ht ht' (by unfold defect; omega)
    exact hg _ _ _)
  have hl : 2*slope j q t ≤ ∑ π, ∑ x, f π x := by
    rw [slope, mul_sum]
    refine sum_le_sum fun π _ => ?_
    rw [← mul_assoc, show (∑ x, f π x) =
      ((univ.filter (bad π)).card:ℝ)*t^(defect π-1) from by
        simp only [f, ← sum_filter,sum_const,nsmul_eq_mul]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bad_count π) (by positivity)
  rw [mul_comm (2:ℝ),mul_assoc]
  refine ((mul_le_mul_of_nonneg_left hl hm.le).trans h).trans ?_
  rw [series,mul_sum]
  refine sum_le_sum fun π _ => ?_
  convert mul_le_mul_of_nonneg_right (reverse_count π) (pow_nonneg ht (defect π)) using 1
  simp only [g,sum_mul,ite_mul,one_mul,zero_mul]

/-- A lower bound on the probability that the pairing is simple. -/
theorem full_lower (D : ℕ) (M : ℝ) (hj : ∑ v, j v = 2*q)
    (hd : ∀ v, j v ≤ D) (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) :
    (Nat.factorial (2*q):ℝ) * Real.exp (-(∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3))/(2*M)) ≤
      (full j q).card := by
  let A := ∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3)
  let r := -A/(2*M)
  let Z := fun t => series j q t * Real.exp (r*t)
  have hD (t : ℝ) : HasDerivAt Z
      (slope j q t * Real.exp (r*t) + series j q t * (Real.exp (r*t) * (r*1))) t := by
    exact (series_deriv j q t).mul ((hasDerivAt_id' t).const_mul r).exp
  have hZ : AntitoneOn Z (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨h0,h1⟩ := interior_subset ht
    have hs := slope_bound D M t hd hm hb h0 h1
    have hr : slope j q t + series j q t * r ≤ 0 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*M by positivity)
      rw [mul_zero,mul_add,mul_left_comm _ (series j q t)]
      rw [show 2*M*r = -A by unfold r; field_simp]
      unfold A
      linarith only [hs]
    rw [(hD t).deriv]
    convert mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos (r*t)).le using 1
    ring
  have h := hZ (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [Z, series_at_one hj, series_at_zero, mul_zero, mul_one,Real.exp_zero] using h

/-- Tilt by the edge interaction using the first moment under simple pairings. -/
theorem weighted_layouts (D : ℕ) (M η : ℝ) (hj : ∑ v, j v = 2*q)
    (hd : ∀ v, j v ≤ D) (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) (hη : 0 ≤ η) :
    let U := ∑ v, (j v:ℝ)^2
    let A := ∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3)
    (Nat.factorial (2*q):ℝ) * Real.exp (-A/(2*M) - η * (U^2/(2*M))) ≤
      ∑ π ∈ full j q, Real.exp (-η * ∑ e ∈ support π, ways (support π) e) := by
  intro U A
  let b := U^2/(2*M)
  let W (π : Layout j q) := ∑ e ∈ support π, ways (support π) e
  have hW : (∑ π ∈ full j q, W π) ≤ (full j q).card * b := pair_weight D M hj hd hm hb
  have hJ : ((full j q).card:ℝ) ≤ ∑ π ∈ full j q, Real.exp (η*(b-W π)) := by
    refine le_trans ?_ (sum_le_sum fun _ _ => Real.add_one_le_exp _)
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg hη (sub_nonneg.mpr hW))
  rw [sub_eq_add_neg,Real.exp_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((full_lower D M hj hd hm hb).trans hJ)
    (Real.exp_pos _).le).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun π _ => by
    rw [← Real.exp_add]
    congr 1
    unfold W b
    ring

end Pairing

end EdgeOrders
