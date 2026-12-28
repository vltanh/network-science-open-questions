module

public import DelayLayout.Geometry

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

variable {X : Type} [AddCommGroup X]

private def diff (f : X → ℝ) (v : X) (k : ℕ) (x : X) : ℝ :=
  (f (x + (2^k : ℕ) • v) - f x) / 2^k

private def shift (v : X) (k : ℕ) (a : Fin 4) : Equiv.Perm X :=
  if a.val < 2 then Equiv.refl X else Equiv.addRight ((2^k : ℕ) • v)

private theorem double (v : X) (k : ℕ) :
    (2^(k+1) : ℕ) • v = (2^k : ℕ) • v + (2^k : ℕ) • v := by
  rw [pow_succ, mul_nsmul, two_nsmul]

private theorem slopeMean (f : X → ℝ) (v : X) (k : ℕ) (x : X) :
    ∑ a, diff f v k (shift v k a x) = 4 * diff f v (k+1) x := by
  rw [Fin.sum_univ_four]
  norm_num [shift, diff, double, ← add_assoc, pow_succ (2 : ℝ)]
  ring

/-- Realize normalized dyadic slopes and their midpoint discrepancies. `lem:slopes` -/
theorem slopes {X : Type} [AddCommGroup X] (f : X → ℝ) (v : X)
    (hb : ∀ x, |f (x+v) - f x| ≤ 1) :
    ∃ p : Profile X, (∀ k x, p.u k x = (f (x + (2^k : ℕ) • v) - f x) / 2^k) ∧
      ∀ k x, (2^k : ℝ)^2 * contrast p k x =
        4 * (f (x + (2^k : ℕ) • v) - (f x + f (x + (2^(k+1) : ℕ) • v))/2)^2 := by
  let p : Profile X := ⟨diff f v, shift v, slopeMean f v, by simpa [diff] using hb⟩
  refine ⟨p, fun _ _ => rfl, ?_⟩
  intro k x
  rw [← chord]
  unfold contrast
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_pow]
  apply congrArg (· ^ (2 : ℕ))
  by_cases h : a.val < 2 <;>
    simp only [p, shift, halves, h, ↓reduceIte, Equiv.refl_apply, Equiv.coe_addRight, diff,
      double, ← add_assoc, pow_succ (2 : ℝ)] <;> field_simp

private def block (f : X → ℝ) (v w : X) (k : ℕ) (x : X) : ℝ :=
  (∑ i ∈ range (2^k), ∑ j ∈ range (2^k), f (x + i • v + j • w)) / 4^k

private theorem blockMean (f : X → ℝ) (v w : X) (k : ℕ) (x : X) :
    ∑ a : Fin 4, block f v w k (x + (2^k : ℕ) • corner v w a) =
      4 * block f v w (k+1) x := by
  rw [Fin.sum_univ_four]
  have hn : (2^(k+1) : ℕ) = 2^k + 2^k := by rw [pow_succ, mul_two]
  norm_num [corner, nsmul_add]
  simp only [block, hn, sum_range_add, add_nsmul, sum_add_distrib, pow_succ (4 : ℝ)]
  simp only [add_assoc (G := X), add_left_comm (G := X), add_comm (G := X)]
  ring

/-- Realize square averages by translations to the quadrants. `lem:squares` -/
theorem squares {X : Type} [AddCommGroup X] (f : X → ℝ) (v w : X)
    (hb : ∀ x, |f x| ≤ 1) :
    ∃ p : Profile X, (∀ k x, p.u k x =
      (∑ i ∈ range (2^k), ∑ j ∈ range (2^k), f (x + i • v + j • w)) / 4^k) ∧
      ∀ k a, p.move k a = Equiv.addRight ((2^k : ℕ) • corner v w a) := by
  refine ⟨⟨block f v w, fun k a => Equiv.addRight ((2^k : ℕ) • corner v w a),
    blockMean f v w, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  simpa [block] using hb

end DelayLayout
