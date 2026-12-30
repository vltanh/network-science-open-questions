module

public import HallTables.Stream

public section
open Finset
open HallTables
open scoped Classical BigOperators

namespace HallTablesChallenge

theorem newton {q : ℕ} (H : ℕ → Point q → ℚ) (recurrence : Newton H)
    (r : ℕ) (x : Point q) :
    H r x = if mass x = r then 1 else 0 := by
  exact HallTables.newton H recurrence r x

theorem pivot {q : ℕ} [NeZero q] (x y : Point q) (deg : mass x ≤ mass y) :
    (∑ i : Fin q, if aligned i univ x y then (-1:ℚ)^i.val else 0) =
      if x ≤ y then 1 else 0 := by
  exact HallTables.pivot x y deg

theorem inject {q : ℕ} (x y : Point q) (i : Fin q) (deg : mass x = mass y)
    (eq : ∀ j, j ≠ i → x j = y j) : x = y := by
  exact HallTables.inject x y i deg eq

theorem sweep {q : ℕ} (A : Finset (Point q)) (f : Point q → ℚ)
    (i j : Fin q) (S : Finset (Fin q)) (y : Point q)
    (bound : ℕ) (cap : ∀ x ∈ A, x j ≤ bound) (ne : j ≠ i) (fresh : j ∉ S) :
    stage A f i (insert j S) y =
      ∑ a ∈ range (bound+1), if halfLine i j a (y j)
        then stage A f i S (Function.update y j a) else 0 := by
  exact HallTables.sweep A f i j S y bound cap ne fresh

theorem transfer {q : ℕ} [NeZero q] (H : ℕ → Point q → ℚ) (recurrence : Newton H)
    (A : Finset (Point q)) (f : Point q → ℚ) (y : Point q) (r : ℕ)
    (deg : ∀ x ∈ A, mass y = mass x + r) :
    (∑ i : Fin q, (-1:ℚ)^i.val * stage A f i univ y) =
      ∑ x ∈ A, if x ≤ y then f x * H r (y - x) else 0 := by
  exact HallTables.transfer H recurrence A f y r deg

theorem profile (a d b j : ℕ) :
    2^j * ((sheet a d).coeff j).coeff b =
      2^j * (d.choose j : ℤ) * term a (d-j) b := by
  exact HallTables.profile a d b j

theorem differential (a h : ℕ) :
    (1 + 4 * Polynomial.X + 3 * Polynomial.X^2) * Polynomial.derivative (line a h) =
      (Polynomial.C ((a:ℤ)+3*h) + Polynomial.C (3*((a:ℤ)+h))*Polynomial.X) * line a h := by
  exact HallTables.differential a h

theorem coefficients (a h : ℕ) :
    term a h 0 = 1 ∧ term a h 1 = (a:ℤ) + 3*h ∧
    ∀ b : ℕ, (b+2:ℤ) * term a h (b+2) =
      ((a:ℤ) + 3*h - 4*(b+1)) * term a h (b+1) +
      3 * ((a:ℤ)+h-b) * term a h b := by
  exact HallTables.coefficients a h

theorem stream (n : ℕ) (f : ℕ → ℤ) (b : ℕ) (bound : 2*b ≤ n) :
    ((n-2*b).factorial : ℤ) * foldPairs n f b =
      ∑ t ∈ range (b+1), ((n-2*t).factorial : ℤ) * 2^t * t.factorial * f t := by
  exact HallTables.stream n f b bound

end HallTablesChallenge
