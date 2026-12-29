module

public import DisjointDensity.KernelDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type} [Fintype V]

theorem form_mark (H : Kernel V) (S T : Finset V) :
    form H (mark S) (mark T) = rectangle H S T := by
  classical
  unfold form mark rectangle
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [sum_filter, sum_ite_irrel, sum_const_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem mark_compl (S : Finset V) : (fun i => 1 - mark S i) = mark Sᶜ := by
  ext i
  by_cases h : i ∈ S <;> simp [mark, h]

private def hit (H : Kernel V) (x : V → ℝ) := form H x (fun i => 1 - x i)

private theorem interpolate (H : Kernel V) (x : V → ℝ) (v : V) (hv : H v v = 0) :
    hit H x = x v * hit H (Function.update x v 1) +
      (1 - x v) * hit H (Function.update x v 0) := by
  unfold hit form
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i = v <;> by_cases hj : j = v <;>
    simp [hi, hj, Function.update_of_ne, hv] <;> ring

private theorem roundStep (H : Kernel V) (hH : ∀ i, H i i = 0)
    (A : Finset V) (x : V → ℝ) (hx : Box x)
    (hA : ∀ i, i ∉ A → x i = 0 ∨ x i = 1) :
    ∃ S : Finset V, hit H x ≤ rectangle H S Sᶜ := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    let S := univ.filter fun i => x i = 1
    have eq : x = mark S := by
      ext i
      rcases hA i (notMem_empty _) with h|h <;> simp [mark, S, h]
    refine ⟨S, le_of_eq ?_⟩
    rw [eq, hit, mark_compl, form_mark]
  | @insert v A hv ih =>
    have next (a : ℝ) (ha : a = 0 ∨ a = 1) :
        ∃ S : Finset V, hit H (Function.update x v a) ≤ rectangle H S Sᶜ := by
      apply ih
      · intro i
        by_cases h : i = v
        · rcases ha with rfl|rfl <;> simp [h]
        · simpa [h] using hx i
      · intro i hi
        by_cases h : i = v
        · simpa [h] using ha
        · simpa [h] using hA i (by simp [h, hi])
    obtain ⟨S, hS⟩ := next 1 (Or.inr rfl)
    obtain ⟨T, hT⟩ := next 0 (Or.inl rfl)
    rw [interpolate H x v (hH v)]
    have hp := (hx v).1
    have hn := sub_nonneg.mpr (hx v).2
    rcases le_total (rectangle H S Sᶜ) (rectangle H T Tᶜ) with h|h
    · exact ⟨T, by linarith only [mul_le_mul_of_nonneg_left (hS.trans h) hp,
        mul_le_mul_of_nonneg_left hT hn]⟩
    · exact ⟨S, by linarith only [mul_le_mul_of_nonneg_left hS hp,
        mul_le_mul_of_nonneg_left (hT.trans h) hn]⟩

/-- A loopless cut form attains its maximum on indicator vectors. See `lem:roundCut`. -/
theorem roundCut (V : Type) [Fintype V] (H : Kernel V) (hH : ∀ i, H i i = 0)
    (x : V → ℝ) (hx : Box x) :
    ∃ S : Finset V, form H x (fun i => 1 - x i) ≤ rectangle H S Sᶜ := by
  exact roundStep H hH univ x hx fun i hi => False.elim (hi (mem_univ _))

end DisjointDensity
