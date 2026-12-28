module

public import PrimedExcess.Answer

public section
open Finset Function PowerSeries
open PrimedExcess
open scoped Classical

namespace PrimedExcessChallenge

theorem scaling (r d m j a b c e f : ℚ) (hm : m = 6*r - 2*d + 3)
    (hj : j = 2*r-d) (hu : m ≠ 4) (hv : m ≠ 6) :
    step m j a b c e f = 108/(m-6) *
      ((r-d/3)*(r-1/2-d/3)*a -
       (r-d/2)*(r-1/2-d/2)*c -
       4/3*(r+1/6-d/3)*(r-1/2-d/3)*b +
       4*(r-d/2)*(r-1/2-d/3)*(r-d/3)/(r-1/6-d/3)*e -
       4*(r+1/6-d/3)*(r-1/2-d/3)*f) := by
  exact PrimedExcess.scaling r d m j a b c e f hm hj hu hv

theorem unique (F G : ℕ → S) (hf : law F) (hg : law G)
    (j d : ℕ) (he : Even (j+d)) : coeff d (F j) = coeff d (G j) := by
  exact PrimedExcess.unique F G hf hg j d he

theorem construction : ∃ V J : S, adapted V J := by
  exact PrimedExcess.construction

theorem initial (V J : S) (h : adapted V J) : coeff 1 V = -1 := by
  exact PrimedExcess.initial V J h

theorem compatibility (V J : S) (hd : D V = 3 * (J - V)) :
    2*(K V*J + 6*X)*B V J = K V * D (A V J) - 12*X*(J+4*X)*A V J := by
  exact PrimedExcess.compatibility V J hd

theorem columns (V J : S) (h : adapted V J) (j : ℕ) :
    residual V J j = 0 := by
  exact PrimedExcess.columns V J h j

theorem transfer (V J : S) (hd : D V = 3 * (J - V)) (j d s : ℕ) :
    (3*(j:ℚ)+d-s) * atShift (V^j) d s =
      3*(j:ℚ) * atShift (col V J (j-1)) d s := by
  exact PrimedExcess.transfer V J hd j d s

theorem projection (V J : S) (hd : D V = 3 * (J - V)) (j d : ℕ)
    (he : Even (j+d)) :
    coeff d (residual V J j) =
      step (orderParam j d) j (coeff d (col V J j)) (atShift (col V J (j+1)) d 1)
        (coeff d (col V J (j-2))) (atShift (col V J (j-1)) d 1)
        (atShift (col V J j) d 2) := by
  exact PrimedExcess.projection V J hd j d he

theorem solves (V J : S) (h : adapted V J) : law (col V J) := by
  exact PrimedExcess.solves V J h

theorem values (V J : S) (h : coeff 0 V = 1) (j d : ℕ) :
    (newton V J d).eval (j:ℚ) = coeff d (col V J j) := by
  exact PrimedExcess.values V J h j d

theorem top (V J : S) (h : adapted V J) (d : ℕ) :
    (newton V J d).natDegree = d ∧
    (newton V J d).leadingCoeff = (-1:ℚ)^d / (d.factorial:ℚ) := by
  exact PrimedExcess.top V J h d

theorem root (V J : S) (h : adapted V J) (d : ℕ) (hd : 0 < d) :
    (diagonal V J d).eval ((d:ℚ)/3-1/2) = 0 := by
  exact PrimedExcess.root V J h d hd

theorem formula (F : ℕ → S) (hf : law F) :
    ∃ V J : S, adapted V J ∧ ∀ d : ℕ,
      (diagonal V J d).natDegree = d ∧
      (diagonal V J d).leadingCoeff = (-2:ℚ)^d / (d.factorial:ℚ) ∧
      (0 < d → (diagonal V J d).eval ((d:ℚ)/3-1/2) = 0) ∧
      ∀ r : ℕ, d ≤ 2*r →
        (diagonal V J d).eval (r:ℚ) = coeff d (F (2*r-d)) := by
  exact PrimedExcess.formula F hf

end PrimedExcessChallenge
