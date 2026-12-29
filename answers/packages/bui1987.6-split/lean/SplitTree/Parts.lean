module

public import SplitTree.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SplitTree



/-- Sparse incidences and bounded local marks imply a hypergraph cut margin. See `lem:hyper`. -/
theorem hyperMargin (d s t w e : ℤ)
    (hd : 3 ≤ d) (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2-1)*s)
    (hw : 10*w ≤ 11*s) (he : 2*e ≤ w) :
    s ≤ 3*(d*s-2*t-w-e) := by
  have h : (d+1)/2 - 1 ≤ d - 2 := by omega
  have hm := mul_le_mul_of_nonneg_right h hs
  linarith

/-- Sparse internal edges and bounded local marks imply a graph cut margin. See `lem:graph`. -/
theorem graphMargin (d s t w : ℤ)
    (hd : 5 ≤ d) (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2-1)*s)
    (hw : 5*w ≤ 6*s) : s ≤ 2*(d*s-2*t-2*w) := by
  have h : (d+1)/2 - 1 ≤ d - 3 := by omega
  have hm := mul_le_mul_of_nonneg_right h hs
  linarith

/-- One directed capacity arc charges precisely the split nets. See `lem:gadget`. -/
theorem gadget (l r : Bool) :
    incidence l r l (!r) ∧ charge l (!r) = (if l && r then 1 else 0) ∧
    ∀ a b, incidence l r a b → charge l (!r) ≤ charge a b := by
  unfold incidence charge
  cases l <;> cases r <;> decide

/-- Threshold error is controlled by twice the scaled mass discrepancy. See `lem:round`. -/
theorem rounding (x : ℝ) (a : Bool) :
    |bit (threshold x) - bit a| ≤ 2 * |x - bit a| := by
  have h₁ := le_abs_self (x - bit a)
  have h₂ := neg_le_abs (x - bit a)
  cases a <;> by_cases h : 1 ≤ 2*x <;> simp [threshold, bit, h] at h₁ h₂ ⊢ <;> linarith

/-- Thresholding a row bounds its Hamming error by the total discrepancy. See `lem:row`. -/
theorem row {V : Type} (I : Finset V) (x : V → ℝ) (A : V → Bool) :
    hd I (fun i => threshold (x i)) A ≤ 2 * ∑ i ∈ I, |x i - bit (A i)| := by
  unfold hd
  rw [mul_sum]
  exact sum_le_sum fun i _ => rounding (x i) (A i)

/-- Hamming distances satisfy the triangle inequality. See `lem:tri`. -/
theorem triangle {V : Type} (I : Finset V) (A X Y : V → Bool) :
    hd I A Y ≤ hd I A X + hd I X Y := by
  unfold hd
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact abs_sub_le (bit (A i)) (bit (X i)) (bit (Y i))

/-- The penalty cannot overturn a stronger near-cut margin. See `thm:near`. -/
theorem refine {V : Type} (I : Finset V) (A X Y : V → Bool)
    (c d α ε : ℝ) (hα : 0 < α) (hε : α < ε)
    (hdist : 0 < hd I A X) (hm : c + ε * hd I A X ≤ d) :
    c + α * hd I A Y < d + α * hd I X Y := by
  have h₁ := mul_le_mul_of_nonneg_left (triangle I A X Y) hα.le
  have h₂ := mul_lt_mul_of_pos_right hε hdist
  linarith

/-- A distant competitor cannot win against a low-cost target. See `thm:far`. -/
theorem exclude {V : Type} (I : Finset V) (A X Y : V → Bool)
    (c d α s : ℝ) (hα : 0 < α) (hn : 0 ≤ d)
    (hs : s ≤ 2 * hd I A X) (hy : 8 * hd I A Y ≤ s)
    (hc : 4 * c < α * s) :
    c + α * hd I A Y < d + α * hd I X Y := by
  have h := triangle I A Y X
  have hs' : hd I Y X = hd I X Y := by
    unfold hd
    exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)
  rw [hs'] at h
  have ht : 4 * hd I A Y + s ≤ 4 * hd I X Y := by linarith
  have hu := mul_le_mul_of_nonneg_left ht hα.le
  linarith

end SplitTree
