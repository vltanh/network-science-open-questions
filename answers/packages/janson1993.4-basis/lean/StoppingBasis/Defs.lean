module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Function Matrix
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StoppingBasis

def weight (n m : ℕ) : ℚ :=
  2^(m-1) * ((m-1).factorial : ℚ) / (n:ℚ)^(2*m)

def conv {K : Type} [CommRing K] (f g : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (n+1), (n.choose i : K) * f i * g (n-i)

/-- Weights of the stopping operator reduced at vertex counts one modulo p. -/
def primeSum (p M : ℕ) (b : ℕ → ZMod p) : ZMod p :=
  ∑ m ∈ Icc 1 M, 2^(m-1) * ((m-1).factorial : ZMod p) * b m

variable {K : Type} [Field K]

/-- Coefficients of the tree derivation on a coset of integral powers. -/
def diff (γ : K) (f : ℤ → K) (j : ℤ) : K :=
  (γ + j + 1) * f (j+1) - (γ + j + 2) * f (j+2)

/-- Coefficients of the part of the stopping operator preserving the w degree. -/
def drift (γ : K) (s : ℤ) (f : ℤ → K) (j : ℤ) : K :=
  (1 + 2 * (γ + j + 1)) * f (j+1) - (1 + 2*s + 2*(γ+j)) * f j

/-- A row is the polynomial in w at one degree of T. -/
abbrev Row (K : Type) [Field K] := ℕ →₀ K

abbrev Series (K : Type) [Field K] := ℕ → Row K

def mon (r : ℕ) : Row K := Finsupp.single r 1

/-- The positive columns are adjacent pairs. The first column is complementary. -/
def pivot (d : Row K →ₗ[K] Row K) : Prop :=
  ∃ (a b : ℕ → K) (ψ : Row K →ₗ[K] K), (∀ r, a r ≠ 0) ∧
    (∀ r, d (mon (r+1)) = a r • mon (r+1) + b r • mon r) ∧
    ψ (mon 0) ≠ 0 ∧ ψ (d (mon 0)) = 1 ∧ ∀ r, ψ (d (mon (r+1))) = 0

abbrev Family (K : Type) [Field K] := ℕ → Row K →ₗ[K] Series K

def diagonal (b : Family K) (i : ℕ) : Row K →ₗ[K] Row K :=
  (LinearMap.proj i).comp (b i)

/-- Synthesis in increasing degree of T. -/
def assemble (b : Family K) (x : Series K) (n : ℕ) : Row K :=
  ∑ i ∈ range (n+1), b i (x i) n

/-- A test at n uses only the rows through n. -/
def localTest (φ : ℕ → Series K →ₗ[K] K) : Prop :=
  ∀ n f g, (∀ i, i ≤ n → f i = g i) → φ n f = φ n g

/-- The distinguished vector at level zero is null. At positive levels it gives
the binomial column. All other vectors are null. -/
def images (φ : ℕ → Series K →ₗ[K] K) (b : Family K) : Prop :=
  ∀ n i x, 0 < n → φ n (b i x) = if i = 0 then 0 else (n.choose i : K) * x 0

end StoppingBasis
-- END SHARED DEFINITIONS
