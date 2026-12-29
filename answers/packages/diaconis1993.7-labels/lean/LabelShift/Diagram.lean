module

public import LabelShift.Routes

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelShift

variable {V : Type}

variable {I : Type} [Fintype I] {n j : ℕ}

private theorem short (D : Diagram I n j) (r : ℕ) (hj : j ≤ r) (hs : j ≤ n / 2) :
    2 * j * price n r ≤ twice D := by
  let m := D.width - j + 2
  have sec : D.second ≤ j := by have h := D.below; omega
  have x : m * D.second ≤ boxes D.width D.second 1 := by
    unfold boxes
    rw [mul_comm]
    apply Nat.mul_le_mul_left
    unfold m
    omega
  have y : m * (∑ i, D.rest i) ≤ ∑ i, boxes D.width (D.rest i) (D.depth i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold boxes
    rw [mul_comm]
    apply Nat.mul_le_mul_left
    have h := D.bounded i
    have t := D.deep i
    unfold m
    omega
  have p : 2 * price n r ≤ n + m := by
    have h := D.size
    unfold price m
    omega
  have q : m * j ≤ boxes D.width D.second 1 +
      ∑ i, boxes D.width (D.rest i) (D.depth i) := by
    have z := Nat.add_le_add x y
    rw [← mul_add, D.below] at z
    exact z
  unfold twice
  nlinarith only [Nat.mul_le_mul_right j p, q]

private theorem tax (w y k : ℕ) (hk : 2 ≤ k) (hy : y ≤ w) :
    3*y + (if y = 0 then 0 else w) ≤ boxes w y k := by
  by_cases h : y = 0
  · simp [h, boxes]
  rw [ite_eq_right h]
  unfold boxes
  have he : 1 ≤ y := by omega
  have hp := Nat.mul_le_mul_left y (show w - y + 4 ≤ w - y + 2*k by omega)
  have hs := Nat.mul_le_mul_right (w-y) he
  nlinarith only [hp, hs, Nat.sub_add_cancel hy]

private theorem tall (D : Diagram I n j) (r : ℕ) (hj : j ≤ r) (hs : n / 2 < j) :
    2 * j * price n r ≤ twice D := by
  have hsize := D.size
  have ha := D.below
  have ho := D.ordered
  have p : 2 * price n r ≤ n + 3 := by unfold price; omega
  have k : ∃ i, D.rest i ≠ 0 := by
    by_contra! h
    simp [h] at ha
    omega
  obtain ⟨i, hi⟩ := k
  have y := sum_le_sum (s := univ) fun i _ =>
    tax D.width (D.rest i) (D.depth i) (D.deep i) ((D.bounded i).trans ho)
  rw [sum_add_distrib, ← mul_sum] at y
  have z : D.width ≤ (∑ a, if D.rest a = 0 then 0 else D.width) := by
    have h := single_le_sum (f := fun a => if D.rest a = 0 then 0 else D.width)
      (fun a _ => Nat.zero_le _) (mem_univ i)
    simpa [hi] using h
  have x : 2 * D.second ≤ boxes D.width D.second 1 := by
    unfold boxes
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold twice
  nlinarith only [Nat.mul_le_mul_right j p, ha, x, ho, y, z]

/-- A lower bound on twice the complete-graph scalar. See `lem:content`. -/
theorem content {I : Type} [Fintype I] (n r j : ℕ) (D : Diagram I n j) (hj : j ≤ r) :
    2 * j * price n r ≤ twice D := by
  rcases le_or_gt j (n / 2) with h|h
  · exact short D r hj h
  exact tall D r hj h

/-- A uniform price on a component controlled by independent coordinate moves. See `thm:reverse`. -/
theorem universal {Ω E I : Type} [Fintype Ω] [Fintype E] [Fintype I]
    (M : Moves Ω E) (w : E → ℝ) (f : Ω → ℝ) (n r j : ℕ) (D : Diagram I n j)
    (Λ N : ℝ) (hw : ∀ e, 0 ≤ w e) (hj : j ≤ r) (hl : 0 ≤ Λ) (hn : 0 ≤ N)
    (ht : tensor M w f ≤ j * Λ * N) :
    price n r * form M.go w f ≤ Λ * (twice D / 2 : ℝ) * N := by
  have h := (collision M w f hw).trans ht
  have hp : (2:ℝ) * j * price n r ≤ twice D := by exact_mod_cast content n r j D hj
  have a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (price n r))
  have b := mul_le_mul_of_nonneg_right hp (mul_nonneg hl hn)
  linarith only [a,b]

/-- The two-row scalar for the matching witness. See `lem:tight`. -/
theorem tight (n r p : ℕ) (hp : p = min r (n / 2)) :
    2 * p * price n r = n * p + boxes (n - p) p 1 := by
  have hp' : p ≤ n := by omega
  have hp'' : p ≤ n-p := by omega
  unfold boxes price
  rw [← hp]
  nlinarith only [congrArg (fun x => x*p) (Nat.sub_add_cancel hp'),
    congrArg (fun x => x*p) (Nat.sub_add_cancel hp'')]

end LabelShift
