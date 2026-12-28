module

public import TopOrder.Local

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopOrder

set_option maxHeartbeats 850000 in
/-- A two-row determinant expansion with the source indices in increasing order. See `lem:expand`. -/
theorem expandGap (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (h e : ℕ → ℝ) (i j : ℕ) :
    gap (act s a h) (act s a e) i j = ∑ v ∈ s, ∑ w ∈ s,
      if v < w then gap (a i) (a j) v w * gap h e v w else 0 := by
  let u (v w : ℕ) := a i v*a j w*gap h e v w
  let b (v w : ℕ) := if v < w then gap (a i) (a j) v w * gap h e v w else 0
  have eq : gap (act s a h) (act s a e) i j = ∑ v ∈ s, ∑ w ∈ s, u v w := by
    unfold gap act
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    unfold u gap
    ring
  have sym (f : ℕ → ℕ → ℝ) :
      (∑ v ∈ s, ∑ w ∈ s, (f v w + f w v)) = 2 * ∑ v ∈ s, ∑ w ∈ s, f v w := by
    simp only [sum_add_distrib, two_mul]
    rw [sum_comm (f := fun v w => f w v)]
  rw [eq]
  change _ = ∑ v ∈ s, ∑ w ∈ s, b v w
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← sym, ← sym]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rcases lt_trichotomy v w with hlt|rfl|hgt
  · simp only [u, b, hlt, not_lt_of_ge hlt.le, ite_true, ite_false, gap]
    ring
  · simp only [u, b, gap, lt_irrefl, ite_false]
    ring
  · simp only [u, b, hgt, not_lt_of_ge hgt.le, ite_true, ite_false, gap]
    ring

/-- A strict increase when the omitted mass is restored. See `lem:gain`. -/
theorem gain (x y u v p q : ℝ) (hx : 0 < x) (hu : 0 < u) (hp : u ≤ p)
    (he : 0 ≤ x*v-u*y) (hf : 0 < u*q-p*v) :
    x*v-u*y < x*q-p*y := by
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [mul_nonneg (sub_nonneg.mpr hp) he, mul_pos hx hf]

/-- Nonnegative minors and ordered losses give strict determinant growth. See `thm:propagate`. -/
theorem propagate (s t : Finset ℕ) (a : ℕ → ℕ → ℝ) (h e p : ℕ → ℝ)
    (ho : ordered s h e) (hm : minors s t a)
    (hd : ∀ i ∈ s, a i i = 1) (hz : ∀ i ∈ s, ∀ j ∈ s, i < j → a i j = 0)
    (hh : ∀ i ∈ t, 0 < act s a h i)
    (he : ∀ i ∈ t, 0 < act s a e i ∧ act s a e i ≤ p i)
    (hf : ∀ i ∈ t, ∀ j ∈ t, i < j → 0 < gap (act s a e) p i j)
    (i j : ℕ) (hi : i ∈ t) (hj : j ∈ t) (hij : i < j) :
    0 < gap (act s a h) p i j ∧
    (i ∈ s → j ∈ s → gap h e i j < gap (act s a h) p i j) := by
  let b (v w : ℕ) := if v < w then gap (a i) (a j) v w * gap h e v w else 0
  have bpos (v : ℕ) (hv : v ∈ s) (w : ℕ) (hw : w ∈ s) : 0 ≤ b v w := by
    unfold b
    split
    · next hlt => exact mul_nonneg (hm i hi j hj hij v hv w hw hlt) (ho v hv w hw hlt)
    · exact le_rfl
  have rows (v : ℕ) (hv : v ∈ s) : 0 ≤ ∑ w ∈ s, b v w := sum_nonneg (bpos v hv)
  have first : 0 ≤ gap (act s a h) (act s a e) i j := by
    rw [expandGap]
    exact sum_nonneg rows
  have next : gap (act s a h) (act s a e) i j < gap (act s a h) p i j :=
    gain _ _ _ _ _ _ (hh i hi) (he i hi).1 (he i hi).2 first (hf i hi j hj hij)
  refine ⟨lt_of_le_of_lt first next, fun hv hw => lt_of_le_of_lt ?_ next⟩
  rw [expandGap]
  have hb : b i j = gap h e i j := by simp [b, hij, gap, hd i hv, hd j hw, hz i hv j hw hij]
  rw [← hb]
  exact (single_le_sum (bpos i hv) hw).trans (single_le_sum rows hv)

end TopOrder
