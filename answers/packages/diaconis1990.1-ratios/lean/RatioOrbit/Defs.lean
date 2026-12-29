module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RatioOrbit

def symmetricChain {k : ℕ} (P : Fin k → Fin k → ℝ) : Prop :=
  (∀ i j, 0 < P i j) ∧ (∀ i j, P i j = P j i) ∧ ∀ i, ∑ j, P i j = 1

def law {k : ℕ} (q : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

def applyTo {k : ℕ} (P : Fin k → Fin k → ℝ) (q : Fin k → ℝ) (i : Fin k) :=
  ∑ j, P i j * q j

def evolve {k : ℕ} (P : Fin k → Fin k → ℝ) (q : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0 => q
  | n+1 => applyTo P (evolve P q n)

def act (a b c d : ℝ) (z : ℝ × ℝ) :=
  (a*z.1 + b*z.2, c*z.1 + d*z.2)

def orbit (a b c d : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => act a b c d (orbit a b c d n)

def ordered (z : ℝ × ℝ) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2

def interior (z : ℝ × ℝ) : Prop := 0 < z.1 ∧ 0 < z.2

def weakAll (a b c d : ℝ) : Prop := ∀ n, ordered (orbit a b c d n)

def strictAll (a b c d : ℝ) : Prop := ∀ n, interior (orbit a b c d (n+1))

def gaps (f : Fin 3 → ℝ) := (f 0 - f 1, f 1 - f 2)

def K : Fin 3 → Fin 3 → ℝ :=
  ![![7/10,2/10,1/10], ![2/10,3/10,5/10], ![1/10,5/10,4/10]]

def v : Fin 4 → ℝ := ![3,1,-1,-3]

def w : Fin 4 → ℝ := ![0,1,-2,1]

def L (t : ℝ) (i j : Fin 4) :=
  (if i = j then (1:ℝ)/2 else 0) + 1/8 + t * (v i * v j + 3*w i*w j)

def V (q : Fin 4 → ℝ) := 3*q 0 + q 1 - q 2 - 3*q 3

def W (q : Fin 4 → ℝ) := q 1 - 2*q 2 + q 3

def cone (q : Fin 4 → ℝ) : Prop := 9*|W q| < 2*V q

def sortedFour (q : Fin 4 → ℝ) : Prop := q 1 ≤ q 0 ∧ q 2 ≤ q 1 ∧ q 3 ≤ q 2

def strictFour (q : Fin 4 → ℝ) : Prop := q 1 < q 0 ∧ q 2 < q 1 ∧ q 3 < q 2

def Q (i j : Fin 4) :=
  (if i = j then (1:ℝ)/2 else 0) + 1/8 + (v i * v j + 4*w i*w j)/200

def U (n : ℕ) := (3/5:ℝ)^n - (1/2:ℝ)^n

def T (n : ℕ) := (31/50:ℝ)^n - (1/2:ℝ)^n

def R (n : ℕ) := T (n+1) / U (n+1)

def start (s : ℝ) : Fin 4 → ℝ := ![1-s,s,0,0]

end RatioOrbit
-- END SHARED DEFINITIONS
