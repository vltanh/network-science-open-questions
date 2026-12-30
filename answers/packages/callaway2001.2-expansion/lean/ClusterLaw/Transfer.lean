module

public import ClusterLaw.Coefficients

@[expose] public section
open Finset
open Filter PowerSeries
open scoped Classical
noncomputable section

namespace ClusterLaw


private def down (a : ℝ) (f : ℝ⟦X⟧) (k j : ℕ) :=
  a*(k+1:ℝ)/(j+1) * coeff (k+1) (f^(j+1))

private theorem split_flux {a : ℝ} (ha : 0 ≤ a) {f : ℝ⟦X⟧} (hf : equation a f) (k j : ℕ) :
    birth a (k+1) (j+1) * (coeff k (f^j)+down a f k (j+1)) = coeff (k+1) (f^(j+1)) ∧
    loss a (k+1) (j+1) * (coeff k (f^j)+down a f k (j+1)) = down a f k j := by
  have h : coeff k (f^j)+down a f k (j+1) =
      (1+a*(k+1:ℝ)/(j+1)) * coeff (k+1) (f^(j+1)) := by
    unfold down
    push_cast
    convert (flux a f hf k j).symm using 1
    ring
  rw [h,birth,loss,down]
  push_cast
  constructor <;> field_simp

private theorem prefix_formula {a : ℝ} (ha : 0 ≤ a) {f : ℝ⟦X⟧}
    (hf : equation a f) (k j N : ℕ) (hj : j+1 ≤ N) :
    (∑ i ∈ range N, coeff k (f^i) * step a (k+1) i (j+1)) +
      birth a (k+1) (j+1) * (∏ r ∈ Ico (j+1) N, loss a (k+1) (r+1)) *
        down a f k N = coeff (k+1) (f^(j+1)) := by
  induction N, hj using Nat.le_induction with
  | base =>
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · rw [step,ite_eq_left (by omega),Ico_self,prod_empty,← (split_flux ha hf k j).1]
      ring
    intro i hi he
    have := mem_range.mp hi
    rw [step,ite_eq_right (by omega),mul_zero]
  | succ N h ih =>
    rw [sum_range_succ,step,ite_eq_left (by omega),prod_Ico_succ_top h,
      ← ih,← (split_flux ha hf k N).2]
    ring

/-- Sum the consecutive losses until the next birth. See `lem:passage`. -/
theorem passage (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) (hf : equation a f)
    (k N j : ℕ) (hk : k < N) (hj : j ≤ N) :
    (∑ i ∈ range N, coeff k (f^i) * step a (k+1) i j) = coeff (k+1) (f^j) := by
  cases j with
  | zero => simp [step,PowerSeries.coeff_one]
  | succ j =>
    have h := prefix_formula ha hf k j N hj
    have hh : down a f k N = 0 := by
      rw [down,support hf (by omega),mul_zero]
    rwa [hh,mul_zero,add_zero] at h

private theorem product_succ (a : ℝ) (n k : ℕ) :
    transfer a n (k+1) = transfer a n k * matrix a n (k+1) := by
  simp [transfer,List.range_succ]

/-- The transfer product gives every coefficient of every power within the cutoff. See `thm:product`. -/
theorem productLaw (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) (hf : equation a f)
    (n k : ℕ) (hk : k ≤ n+1) (j : Fin (n+2)) :
    transfer a n k 0 j = coeff k (f^j.val) := by
  induction k generalizing j with
  | zero =>
    simp only [transfer,List.range_zero,List.map_nil,List.prod_nil,Matrix.one_apply,row_zero hf]
    by_cases h : 0 = j
    · subst j; simp
    rw [ite_eq_right h, ite_eq_right (fun hj => h (Fin.ext hj.symm))]
  | succ k ih =>
    rw [product_succ,Matrix.mul_apply]
    simp only [ih (by omega),matrix]
    rw [Fin.sum_univ_eq_sum_range (fun i => coeff k (f^i) * step a (k+1) i j.val)]
    exact passage a ha f hf k _ j.val (by omega) j.isLt.le

theorem first {a : ℝ} (ha : 0 ≤ a) {f : ℝ⟦X⟧} (hf : equation a f) (k : ℕ) :
    weight a k = coeff k f := by
  simpa [weight] using productLaw a ha f hf k k (by omega) 1

/-- The first column recovers the unique formal solution including its constant coefficient. See `thm:solution`. -/
theorem solution (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) :
    equation a f ↔ f = mk (weight a) := by
  have eq (g) (hg : equation a g) : g = mk (weight a) :=
    PowerSeries.ext fun k => by rw [coeff_mk,first ha hg]
  refine ⟨eq f,fun h => ?_⟩
  obtain ⟨g,hg⟩ := existence a ha
  rw [h,← eq g hg]
  exact hg

/-- The final run of losses has mass equal to the scaled size bias. See `prop:absorbed`. -/
theorem absorbed (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (∑ i : Fin (k+2), transfer a k k 0 i * ∏ r ∈ range (i.val+1), loss a (k+1) (r+1)) =
      a*(k+1:ℝ)*weight a (k+1) := by
  obtain ⟨f,hf⟩ := existence a ha
  rw [first ha hf]
  have he := passage a ha f hf k (k+2) 1 (by omega) (by omega)
  rw [pow_one] at he
  rw [← he]
  rw [← Fin.sum_univ_eq_sum_range (fun i => coeff k (f^i) * step a (k+1) i 1),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [productLaw a ha f hf k k (by omega),step,ite_eq_left (by omega)]
  rw [prod_range_eq_mul_Ico _ (by omega),show loss a (k+1) (0+1) = a*(k+1:ℝ)*birth a (k+1) 1 by
    simp [loss,birth];ring]
  ring

private theorem nonnegative {a : ℝ} (ha : 0 ≤ a) (n k : ℕ) (j : Fin (n+2)) :
    0 ≤ transfer a n k 0 j := by
  induction k generalizing j with
  | zero =>
    simp only [transfer,List.range_zero,List.map_nil,List.prod_nil,Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [product_succ,Matrix.mul_apply]
    refine sum_nonneg fun i _ => mul_nonneg (ih i) ?_
    change 0 ≤ step a _ _ _
    unfold step
    split
    · unfold birth loss
      exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
    exact le_rfl

private theorem conserve {a : ℝ} {f : ℝ⟦X⟧} (hf : equation a f) (k : ℕ) :
    (∑ j ∈ range (k+2), coeff (k+1) (f^j)) + a*(k+1:ℝ)*coeff (k+1) f =
      ∑ j ∈ range (k+1), coeff k (f^j) := by
  have h (j : ℕ) : coeff k (f^j) = coeff (k+1) (f^(j+1)) +
      (down a f k j - down a f k (j+1)) := by
    unfold down
    push_cast
    have ht := flux a f hf k j
    rw [show (j:ℝ)+1+1=j+2 by ring]
    linarith only [ht]
  rw [sum_congr rfl (fun i (_ : i ∈ range (k+1)) => h i),sum_add_distrib,sum_range_sub',
    sum_range_succ']
  rw [show down a f k (k+1) = 0 by rw [down,support hf (by omega),mul_zero]]
  simp [PowerSeries.coeff_one,down]

/-- Conservation of mass up to any population. See `prop:balance`. -/
theorem balance (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (∑ k ∈ range (n+1), a*k*weight a k) + (∑ i, transfer a n n 0 i) = 1 := by
  obtain ⟨f,hf⟩ := existence a ha
  have h (m : ℕ) :
      (∑ k ∈ range (m+1), a*k*weight a k) + (∑ i ∈ range (m+1), coeff m (f^i)) = 1 := by
    induction m with
    | zero => simp [row_zero hf]
    | succ k ih =>
      rw [sum_range_succ _ (k+1),first ha hf,Nat.cast_succ]
      linarith only [conserve hf k,ih]
  simp only [productLaw a ha f hf n n (by omega)]
  rw [Fin.sum_univ_eq_sum_range (fun i => coeff n (f^i)),sum_range_succ _ (n+1),
    support hf (show n < n+1 by omega),add_zero]
  exact h n

/-- The absorption law bounds the first moment. See `thm:moment`. -/
theorem moment (a : ℝ) (ha : 0 < a) :
    (∀ k, 0 ≤ weight a k) ∧ Summable (fun k : ℕ => (k:ℝ)*weight a k) ∧
      a * (∑' k : ℕ, (k:ℝ)*weight a k) ≤ 1 := by
  have h₀ (k : ℕ) : 0 ≤ weight a k := nonnegative ha.le k k 1
  have hb (N : ℕ) : (∑ i ∈ range N, (i:ℝ)*weight a i) ≤ 1/a := by
    rw [le_div_iff₀' ha,mul_sum]
    simp only [← mul_assoc]
    cases N with
    | zero => simp
    | succ n =>
      exact le_trans (le_add_of_nonneg_right
        (sum_nonneg fun i _ => nonnegative ha.le n n i)) (balance a ha.le n).le
  have hsum := summable_of_sum_range_le (f := fun k : ℕ => (k:ℝ)*weight a k)
    (fun k => mul_nonneg (by positivity) (h₀ k)) hb
  exact ⟨h₀,hsum,(le_div_iff₀' ha).mp (le_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hb))⟩

end ClusterLaw
