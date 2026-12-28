module

public import DenseMoments.Tilt

@[expose] public section
open Finset Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace DenseMoments


/-- Reduction of the precision determinant to the combined size moments. See `lem:reduction`. -/
theorem reduction (u v b A B s t d G h : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : b ≠ 0) (ha : A ≠ 0) (hz : B ≠ 0)
    (hd : d = 2*b/v-2) (hg : G = A-4*b+4*b^2/v) (hh : h = b-u-v) :
    b*u*v*A*B * det u v b A B s t d =
      G*(h*(B+u*s^2+v*t^2)+(u*s+v*t)^2) - 4*b^2*h*t^2 := by
  rw [hd, hg, hh]
  unfold det entryA entryB entryC
  field_simp
  ring

/-- First and second slope combinations for the size variable. See `lem:slopes`. -/
theorem slopes (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0) :
    trees c q * slope q + vertices c q * (1/(1-q)^2) =
      1 - (c/2-1)*q/(1-q)^2 ∧
    sizeVar c q + trees c q * slope q ^ 2 + vertices c q * (1/(1-q)^2)^2 =
      (1-q^2/c)/(1-q)^2 + 2*q/(1-q)^2 - (c/2-1)*(q/(1-q)^2)^2 := by
  have hq : 2-q ≠ 0 := by intro h; apply hy; linarith
  unfold sizeVar slope trees vertices missing edges
  constructor <;> field_simp <;> ring

/-- The precision determinant gives the normalization constant of the local law. See `thm:det`. -/
theorem determinant (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0)
    (hu : trees c q ≠ 0) (hv : vertices c q ≠ 0) (hb : edges c q ≠ 0)
    (ha : degreeVar c q ≠ 0) (hz : sizeVar c q ≠ 0) :
    precisionDet c q =
      c/((1-q)*trees c q*vertices c q*degreeVar c q*sizeVar c q) := by
  have hg : 2*edges c q*(c-1)/(1-q) =
      degreeVar c q - 4*edges c q + 4*(edges c q)^2/vertices c q := by
    unfold degreeVar
    rw [show ∀ a b t : ℝ, a + 2*b - t - 4*b + t = a - 2*b by intros; ring]
    unfold edges
    field_simp
    ring
  have hh : c/2-1 = edges c q - trees c q - vertices c q := by
    rw [(centers c q hc).1]
    ring
  have hz' := reduction _ _ _ _ _ (slope q) (1/(1-q)^2) (rate c q) _ _
    hu hv hb ha hz rfl hg hh
  rw [(slopes c q hc hx hy).1, (slopes c q hc hx hy).2] at hz'
  have he : edges c q * trees c q * vertices c q * degreeVar c q * sizeVar c q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hu) hv) ha) hz
  unfold precisionDet
  apply mul_left_cancel₀ he
  rw [hz']
  have hs : edges c q * trees c q * vertices c q * degreeVar c q * sizeVar c q *
      (c/((1-q)*trees c q*vertices c q*degreeVar c q*sizeVar c q)) =
      edges c q * c / (1-q) := by field_simp
  rw [hs]
  unfold edges
  field_simp
  ring

/-- The precision form is positive from the determinant and the direction preserving the edge count. See `lem:positive`. -/
theorem positive (u v b A B s t d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < A) (hz : 0 < B) (he : 0 < det u v b A B s t d)
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < entryA u b A B s * x^2 + 2*entryB b A B s t d*x*y + entryC v b A B t d*y^2 := by
  let p := entryA u b A B s
  let q := entryB b A B s t d
  let r := entryC v b A B t d
  have hs : 0 < p-2*q+r := by
    have h : p-2*q+r = 1/u+1/v+(2+d)^2/A+(s-t)^2/B := by
      unfold p q r entryA entryB entryC
      ring
    rw [h]
    positivity
  change 0 < p*x^2 + 2*q*x*y + r*y^2
  change 0 < p*r-q^2 at he
  by_cases h : x+y = 0
  · have hx : x ≠ 0 := by
      intro hx
      exact hne.elim (fun hx' => hx' hx) (fun hy' => hy' (by linarith))
    rw [show y = -x by linarith, show p*x^2+2*q*x*(-x)+r*(-x)^2 = (p-2*q+r)*x^2 by ring]
    exact mul_pos hs (sq_pos_of_ne_zero hx)
  apply pos_of_mul_pos_right _ hs.le
  rw [show (p-2*q+r)*(p*x^2+2*q*x*y+r*y^2) =
      ((p-q)*x+(q-r)*y)^2+(p*r-q^2)*(x+y)^2 by ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos he (sq_pos_of_ne_zero h))

end DenseMoments
