module

public import SparseColours.Cross

/-! Conditional first and mixed moments from the exponential spacing identities. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

theorem order_first (x l : ℕ) (hx : 0 < x) :
    spacing Nat.cast x l 1 = (x : ℝ) / (x + (l : ℝ)) := by
  unfold spacing
  induction l with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, add_zero]
    exact (div_self (by positivity)).symm
  | succ l ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_succ]
    field_simp
    ring

theorem order_second (x l : ℕ) (hx : 0 < x) :
    spacing Nat.cast x l 2 =
      (x : ℝ) * (x + 1) / ((x + (l : ℝ)) * (x + l + 1)) := by
  unfold spacing
  induction l with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, add_zero]
    exact (div_self (by positivity)).symm
  | succ l ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_succ]
    field_simp
    ring

theorem order_cross (N x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ N) :
    ((N:ℝ)+1) * (N+2) * (spacing Nat.cast x (y-x) 1 * spacing Nat.cast y (N+1-y) 2) =
      x * ((y:ℝ)+1) := by
  have hy' : 0 < y := by omega
  rw [order_first x _ hx, order_second y _ hy', Nat.cast_sub hxy, Nat.cast_sub (by omega),
    Nat.cast_add_one, show (x:ℝ)+((y:ℝ)-x) = y by ring,
    show (y:ℝ)+(N+1-(y:ℝ)) = N+1 by ring, show (N:ℝ)+1+1 = N+2 by ring]
  field_simp

theorem split_spacing (a : ℕ → ℝ) (v u : ℕ) (h : v ≤ u) (t : ℝ) :
    spacing a 0 u t = spacing a 0 v t * spacing a v (u-v) t := by
  simp only [spacing, zero_add]
  conv_lhs =>
    rw [show u = v + (u-v) by omega, Finset.prod_range_add]

theorem extra_product (a : ℕ → ℝ) (v : ℕ) (h : ∀ i < v, 0 < a i) :
    spacing a 0 v 2 = spacing a 0 v 1 * spacing a 0 v 1 *
      ∏ i ∈ Finset.range v, (1 + 1 / (a i * (a i + 2))) := by
  simp only [spacing, zero_add, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hp := h i (Finset.mem_range.mp hi)
  field_simp
  ring

variable {A : Type*} [Fintype A]

theorem order_mean (N : ℕ) (X : A → ℕ) (h : ∀ w, 0 < X w ∧ X w ≤ N) :
    avg (fun w => (X w : ℝ)) =
      ((N:ℝ)+1) * avg (fun w => spacing Nat.cast (X w) (N+1-X w) 1) := by
  rw [← mul_avg]
  congr 1
  funext w
  obtain ⟨lo, hi⟩ := h w
  rw [order_first _ _ lo, Nat.cast_sub (by omega), Nat.cast_add_one,
    show (X w:ℝ)+(N+1-(X w:ℝ)) = N+1 by ring]
  field_simp

theorem clock_moments (N u v : ℕ) (X Y : A → ℕ) (a : ℕ → ℝ)
    (h : ∀ w, 0 < X w ∧ X w ≤ Y w ∧ Y w ≤ N)
    (hu : v ≤ u) (ha : ∀ i < u, 0 < a i)
    (hx : avg (fun w => spacing Nat.cast (X w) (N+1-X w) 1) = spacing a 0 u 1)
    (hy : avg (fun w => spacing Nat.cast (Y w) (N+1-Y w) 1) = spacing a 0 v 1)
    (hxy : avg (fun w => spacing Nat.cast (X w) (Y w-X w) 1 *
          spacing Nat.cast (Y w) (N+1-Y w) 2) =
        spacing a v (u-v) 1 * spacing a 0 v 2) :
    avg (fun w => (X w : ℝ)) = ((N:ℝ)+1) * spacing a 0 u 1 ∧
    avg (fun w => (Y w : ℝ)) = ((N:ℝ)+1) * spacing a 0 v 1 ∧
    avg (fun w => (X w : ℝ) * Y w) -
      avg (fun w => (X w : ℝ)) * avg (fun w => (Y w : ℝ)) =
      avg (fun w => (X w : ℝ)) * avg (fun w => (Y w : ℝ)) *
        (((N:ℝ)+2) / (N+1) *
          (∏ i ∈ Finset.range v, (1 + 1 / (a i * (a i + 2)))) - 1) -
        avg (fun w => (X w : ℝ)) := by
  have px : ∀ w, 0 < X w ∧ X w ≤ N := fun w =>
    ⟨(h w).1, (h w).2.1.trans (h w).2.2⟩
  have py : ∀ w, 0 < Y w ∧ Y w ≤ N := fun w =>
    ⟨lt_of_lt_of_le (h w).1 (h w).2.1, (h w).2.2⟩
  have cross (w : A) :
      (X w:ℝ) * Y w + X w =
        ((N:ℝ)+1) * (N+2) * (spacing Nat.cast (X w) (Y w-X w) 1 *
          spacing Nat.cast (Y w) (N+1-Y w) 2) := by
    rw [order_cross N _ _ (h w).1 (h w).2.1 (h w).2.2]
    ring
  have he := congrArg (avg (A := A)) (funext cross)
  rw [avg_add, mul_avg, hxy] at he
  rw [← eq_sub_iff_add_eq] at he
  rw [he, order_mean N X px, order_mean N Y py, hx, hy, split_spacing a v u hu,
    extra_product a v (fun i hi => ha i (hi.trans_le hu))]
  refine ⟨rfl, rfl, ?_⟩
  field_simp
  ring

end

end SparseColours
