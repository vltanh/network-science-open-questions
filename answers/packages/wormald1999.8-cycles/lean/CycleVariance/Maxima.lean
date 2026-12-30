module

public import CycleVariance.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleVariance



/-- Compatibility of a pair of assignments counts the square of the partition sum. See `lem:pair`. -/
theorem pairing {A P : Type} [Fintype A] [Fintype P]
    (w : A → ℝ) (ok : P → A → ℝ) :
    (∑ a, ∑ b, w a * w b * ∑ p, ok p a * ok p b) =
    ∑ p, (∑ a, w a * ok p a)^2 := by
  simp only [sq,Finset.mul_sum,Finset.sum_mul]
  rw [show (∑ a, ∑ b, ∑ p, w a * w b * (ok p a * ok p b)) =
      ∑ p, ∑ a, ∑ b, w a * w b * (ok p a * ok p b) by
        symm
        rw [Finset.sum_comm]
        exact sum_congr rfl fun i _ => Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem transRows {J : Type} {x y z : J → ℝ}
    (h : proportional x y) (h' : proportional y z) (hy : ∃ j, y j ≠ 0) :
    proportional x z := by
  obtain ⟨c,hc⟩ := hy
  intro a b
  apply mul_right_cancel₀ hc
  calc
    x a * z b * y c = x a * y c * z b := by ring
    _ = x c * (y a * z b) := by rw [h a c]; ring
    _ = x b * z a * y c := by rw [h' a b, show x b*z a*y c = x b*y c*z a by ring,h b c]; ring

/-- Saturation propagates collinearity from the active words to all rows. See `thm:rows`. -/
theorem rows {A I J : Type} [Fintype A] (w v : A → ℝ) (x : I → J → ℝ) (inWord : A → I → Prop)
    (hw : ∀ a, 0 ≤ w a) (hu : ∑ a, w a ≤ 1) (hv : ∀ a, |v a| ≤ 1)
    (hn : ∀ i, ∃ j, x i j ≠ 0)
    (hcol : ∀ a, |v a| = 1 → ∀ i j, inWord a i → inWord a j →
      proportional (x i) (x j))
    (hc : ∀ p : I → Prop, (∀ a, 0 < w a → ∀ i j, inWord a i → inWord a j →
      p i → p j) → ∀ i j, p i → p j) :
    |∑ a, w a * v a| ≤ 1 ∧
    (|∑ a, w a * v a| = 1 → (∑ a, w a) = 1 ∧ ∀ i j, proportional (x i) (x j)) := by
  have hneg : ∀ a, 0 ≤ w a - |w a * v a| := by
    intro a
    rw [abs_mul,abs_of_nonneg (hw a)]
    nlinarith [hw a,hv a]
  have hle : ∑ a, |w a * v a| ≤ ∑ a, w a :=
    sum_le_sum fun a _ => sub_nonneg.mp (hneg a)
  have hbound := abs_sum_le_sum_abs (fun a => w a * v a) univ
  refine ⟨hbound.trans (hle.trans hu),?_⟩
  intro he
  have hsum : ∑ a, (w a - |w a*v a|) = 0 := by
    rw [sum_sub_distrib]
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => hneg a)).mp hsum
  refine ⟨by linarith,?_⟩
  intro i j
  apply hc (fun z => proportional (x i) (x z)) _ i j (fun a b => mul_comm _ _)
  intro a ha l r hl hr hh
  have h := hz a (mem_univ _)
  rw [abs_mul,abs_of_nonneg ha.le] at h
  have hv' : |v a| = 1 := by
    apply mul_left_cancel₀ ha.ne'
    linarith
  exact transRows hh (hcol a hv' l r hl hr) (hn l)

end CycleVariance
