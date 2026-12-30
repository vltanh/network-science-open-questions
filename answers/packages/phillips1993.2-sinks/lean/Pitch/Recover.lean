module

public import Pitch.Walk

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


private lemma chargeSum {O : Type} [Fintype O] (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : O → ℝ) :
    charge a b (∑ i, z i) ≤ ∑ i, charge a b (z i) := by
  have bound (f : O → ℝ) : max (∑ i, f i) 0 ≤ ∑ i, max (f i) 0 := by
    exact max_le (sum_le_sum fun _ _ => le_max_left _ _)
      (sum_nonneg fun _ _ => le_max_right _ _)
  unfold charge
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_neg_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound z) ha)
    (mul_le_mul_of_nonneg_left (bound (fun i => -z i)) hb)

/-- Shared traversals admit a feasible attack at no greater charge. See `thm:recovery`. -/
theorem recover {E O : Type} [Fintype E] [Fintype O] (edge : O → E)
    (z x : O → ℝ) (d : E → ℝ) (a b : E → ℝ → ℝ)
    (hd : ∀ e, 0 ≤ d e) (ha : ∀ e, law (d e) (a e)) (hb : ∀ e, law (d e) (b e))
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ d (edge i)) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ d e) ∧
      (∑ e, y e) ≤ (∑ i, x i) ∧
      bill (fun e => a e (y e)) (fun e => b e (y e)) (collect edge z) ≤
        ∑ i, charge (a (edge i) (x i)) (b (edge i) (x i)) (z i) := by
  let y (e : E) := min (d e) (collect edge x e)
  have hy : ∀ e, 0 ≤ y e ∧ y e ≤ d e := by
    intro e
    refine ⟨le_min (hd e) (sum_nonneg fun i _ => ?_), min_le_left _ _⟩
    split
    · exact (hx i).1
    · exact le_rfl
  have hxy (i : O) : x i ≤ y (edge i) := by
    refine le_min (hx i).2 ?_
    let f (j : O) := if edge j = edge i then x j else 0
    have h : ∀ j ∈ univ, 0 ≤ f j := by
      intro j _
      unfold f
      split
      · exact (hx j).1
      · exact le_rfl
    have z := single_le_sum h (mem_univ i)
    simpa [collect,f] using z
  refine ⟨y,hy,?_,?_⟩
  · rw [← sum_collect edge x]
    exact sum_le_sum (fun _ _ => min_le_right _ _)
  · let r (i : O) := charge (a (edge i) (x i)) (b (edge i) (x i)) (z i)
    change _ ≤ ∑ i, r i
    rw [← sum_collect edge r]
    apply sum_le_sum
    intro e _
    have aa := (ha e).1 _ (hy e).1 (hy e).2
    have bb := (hb e).1 _ (hy e).1 (hy e).2
    refine le_trans (chargeSum _ _ aa bb (fun i => if edge i = e then z i else 0)) ?_
    apply sum_le_sum
    intro i _
    by_cases hi : edge i = e
    · subst e
      simp only [ite_true,r]
      unfold charge
      have ma := (ha (edge i)).2 _ _ (hx i).1 (hxy i) (hy (edge i)).2
      have mb := (hb (edge i)).2 _ _ (hx i).1 (hxy i) (hy (edge i)).2
      exact add_le_add (mul_le_mul_of_nonneg_right ma (le_max_right _ _))
        (mul_le_mul_of_nonneg_right mb (le_max_right _ _))
    · simp [hi,charge]

end Pitch
