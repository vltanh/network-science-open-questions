module

public import Pitch.Priority

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


private lemma onSegment (a b x y : ℝ) (h : |y| ≤ |x|) :
    charge a b (x+y) + charge a b (x + -y) = 2 * charge a b x := by
  unfold charge
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    have p : 0 ≤ x + y := by linarith
    have m : 0 ≤ x + -y := by linarith
    rw [max_eq_left p, max_eq_right (neg_nonpos.mpr p), max_eq_left m,
      max_eq_right (neg_nonpos.mpr m), max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [abs_of_nonpos hx] at h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    have p : x + y ≤ 0 := by linarith
    have m : x + -y ≤ 0 := by linarith
    rw [max_eq_right p, max_eq_left (neg_nonneg.mpr p), max_eq_right m,
      max_eq_left (neg_nonneg.mpr m), max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

/-- A support-minimal optimum admits no nonzero feasible line in its support. See `thm:rigid`. -/
theorem rigidity {E : Type} [Fintype E] (F : (E → ℝ) → Prop)
    (a b x q : E → ℝ) (ho : sparseOpt F a b x)
    (hs : inside x q) (hf : ∀ t : ℝ, F (fun e => x e + t * q e)) :
    q = 0 := by
  by_contra hn
  obtain ⟨e,he⟩ := Function.ne_iff.mp hn
  have nonempty : (univ.filter (fun i => q i ≠ 0)).Nonempty :=
    ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨i,hi,small⟩ := exists_min_image _ (fun j => |x j / q j|) nonempty
  have qi := (mem_filter.mp hi).2
  let t := x i / q i
  have bound (j : E) : |t * q j| ≤ |x j| := by
    by_cases hj : q j = 0
    · simp [hj]
    · rw [abs_mul]
      have h : |t| ≤ |x j / q j| := small j (mem_filter.mpr ⟨mem_univ _,hj⟩)
      rw [abs_div (x j) (q j)] at h
      exact (le_div_iff₀ (abs_pos.mpr hj)).mp h
  let y (r : ℝ) := fun j => x j + r * q j
  have eq : bill a b (y t) + bill a b (y (-t)) = 2 * bill a b x := by
    unfold bill
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [y,neg_mul]
    exact onSegment _ _ _ _ (bound j)
  have pos := (ho.2 (y t) (hf t)).1
  have tight : bill a b (y (-t)) ≤ bill a b x := by linarith
  have sub : inside x (y (-t)) := by
    intro j hj
    simp [y,hj,hs j hj]
  have hi0 : y (-t) i = 0 := by simp [y,t,neg_mul,div_mul_cancel₀ _ qi]
  exact qi (hs i ((ho.2 (y (-t)) (hf (-t))).2 tight sub i hi0))

end Pitch
