module

public import SparseColours.Slices

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {K : ℝ} {f g : ℕ → ℝ}

lemma coefficient_bound (hk : 0 ≤ K) (hg : ∀ i, 0 ≤ g i)
    (h₀ : f 0 ≤ g 0) (hs : ∀ j : ℕ, (j+1:ℝ) * (f (j+1) - g (j+1)) ≤ K * f j)
    (j : ℕ) :
    f j ≤ ∑ i ∈ range (j+1), term K (j-i) * g i := by
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    rw [sum_range_succ,Nat.sub_self,term_zero,one_mul,← sub_le_iff_le_add]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j+1:ℝ))
    refine (hs j).trans ((mul_le_mul_of_nonneg_left ih hk).trans ?_)
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [← mul_assoc,← mul_assoc,← term_step,show j+1-i = j-i+1 by omega]
    apply mul_le_mul_of_nonneg_right _ (hg _)
    apply mul_le_mul_of_nonneg_right _ (term_nn hk _)
    exact_mod_cast show j-i+1 ≤ j+1 by omega

lemma coefficient_sum (hk : 0 ≤ K) (hg : ∀ i, 0 ≤ g i)
    (h₀ : f 0 ≤ g 0) (hs : ∀ j : ℕ, (j+1:ℝ) * (f (j+1) - g (j+1)) ≤ K * f j)
    (L : ℕ) :
    ∑ j ∈ range L, f j ≤ Real.exp K * ∑ j ∈ range L, g j := by
  let T (i j : ℕ) := if i ≤ j then term K (j-i) else 0
  have h (j : ℕ) (hj : j ∈ range L) :
      f j ≤ ∑ i ∈ range L, T i j * g i := by
    refine (coefficient_bound hk hg h₀ hs j).trans ?_
    rw [← sum_subset (range_mono (mem_range.mp hj)) (f := fun i => T i j * g i) ?_]
    · apply sum_le_sum
      intro i hi
      simp [T,Nat.le_of_lt_succ (mem_range.mp hi)]
    · intro i _ hi
      simp [T,show ¬i ≤ j from fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h))]
  refine (sum_le_sum h).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hg _)
  have hh := mem_range.mp hi
  rw [show L = i + (L-i) by omega,sum_range_add]
  have h0 : ∑ a ∈ range i, T i a = 0 := by
    apply sum_eq_zero
    intro a ha
    simp [T,not_le.mpr (mem_range.mp ha)]
  rw [h0,zero_add]
  simpa [T] using series hk (L-i)

variable {E : Type} [Fintype E] (b : E → Bool) {F H : Multiset E → ℝ}

/-- If each deletion of an exceptional occurrence costs at most its charge,
the integrated cost is bounded by the integrated charge times an exponential. -/
lemma delete_cost (L : ℕ)
    (hh : ∀ x, 0 ≤ H x) (hf : ∀ x, 0 ≤ F x)
    (h0 : ∀ x, degree b x = 0 → F x = 0)
    (hc : ∀ x, (degree b x : ℝ) * (F x - H x) ≤
      mark (fun y e => flag b e * F y) x) :
    mass L F ≤ Real.exp (L * rate b) * mass L H := by
  rw [slices b L F,slices b L H]
  refine coefficient_sum (mul_nonneg (Nat.cast_nonneg _) (rate_nn b))
    (fun j => mass_nonneg L (slice_nn b j hh)) (slice_le b L _ fun x hx => by rw [h0 x hx]; exact hh _) ?_ L
  intro j
  have h := mass_mark L (T := fun y e => flag b e * slice b j F y)
    (fun y e => mul_nonneg (flag_nn b e) (slice_nn b j hf y))
  have he : (fun y => avg fun e => flag b e * slice b j F y) =
      fun y => rate b * slice b j F y := funext fun _ => avg_mul _ _
  rw [he,mass_mul,← mul_assoc] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (mass_mono (slice_nn b j hf) (Nat.sub_le L 1)) (mul_nonneg (Nat.cast_nonneg _) (rate_nn b))))
  rw [← mass_sub,← mass_mul]
  apply mass_le
  intro x
  by_cases hj : degree b x = j+1
  · have ht := hc x
    rw [hj,Nat.cast_succ] at ht
    simp only [slice,hj,ite_true]
    refine ht.trans (mark_le x ?_)
    rintro y e rfl
    by_cases hbe : b e = true
    · rw [(incident_step b hbe y).1] at hj
      simp [show degree b y = j by omega]
    · simp [flag,hbe]
  · simp only [slice,hj,ite_false,sub_zero,mul_zero]
    exact mark_nonneg (fun y e => mul_nonneg (flag_nn b e) (slice_nn b j hf y)) x

omit [Fintype E] in
lemma mark_flag (F : Multiset E → ℝ) (x : Multiset E) :
    mark (fun y e => flag b e * F (e ::ₘ y)) x = degree b x * F x := by
  rw [← degree_mark,mul_comm,← mark_mul]
  apply mark_congr
  rintro y e rfl
  exact mul_comm _ _

omit [Fintype E] in
lemma mark_avg {A : Type} [Fintype A] (T : A → Multiset E → E → ℝ) (x : Multiset E) :
    avg (fun a => mark (T a) x) = mark (fun y e => avg fun a => T a y e) x := by
  induction x using Multiset.induction_on generalizing T with
  | empty => simp
  | cons a x ih =>
    simp only [mark_cons,avg_add]
    rw [ih (fun i y e => T i (a ::ₘ y) e)]

lemma losses (L : ℕ) (c : Multiset E → E → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hc : ∀ y e, 0 ≤ c y e)
    (h0 : ∀ x, degree b x = 0 → F x = 0)
    (h : ∀ y e, b e = true → F (e ::ₘ y) ≤ F y + c y e) :
    mass L F ≤ Real.exp (L * rate b) * mass L (mark fun y e => flag b e * c y e) := by
  have hn := mark_nonneg (T := fun y e => flag b e * c y e)
    (fun y e => mul_nonneg (flag_nn b e) (hc y e))
  apply delete_cost b L hn hF h0
  intro x
  by_cases hx : degree b x = 0
  · rw [hx,Nat.cast_zero,zero_mul]
    exact mark_nonneg (fun y e => mul_nonneg (flag_nn b e) (hF y)) x
  have hp : (1:ℝ) ≤ degree b x := by exact_mod_cast Nat.pos_of_ne_zero hx
  rw [mul_sub]
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add le_rfl (le_mul_of_one_le_left (hn x) hp))
  rw [← mark_flag,← mark_add]
  refine mark_le _ fun y e _ => ?_
  by_cases he : b e = true
  · simpa only [flag,he,ite_true,one_mul] using h y e he
  · simp [flag,he]

end SparseColours.Occ
