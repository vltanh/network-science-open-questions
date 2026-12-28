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

/-!
# Bases for stopping configurations

The prime congruence and descent results isolate the finite obstruction
and the determinant argument. The completed basis and nullspace use
explicit hypotheses on the leading rows and the images of the columns.
-/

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

open StoppingBasis
open scoped Classical

namespace StoppingBasisChallenge

theorem telescope (n N : ℕ) (hn : 0 < n) (s : ℕ → ℚ) :
    ∑ j ∈ range N, weight n (j+1) * ((n:ℚ)^2 * s j - 2 * (j+1:ℚ) * s (j+1)) =
      s 0 - 2^N * (N.factorial : ℚ) / (n:ℚ)^(2*N) * s N := by sorry

theorem productProbe {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f g : ℕ → K) :
    conv f g p = f p * g 0 + f 0 * g p ∧
    conv f g (p+1) =
      f (p+1) * g 0 + f p * g 1 + f 1 * g p + f 0 * g (p+1) := by sorry

theorem forestProbe {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E U F : ℕ → K) (w : K) (h0 : E 0 = 1) (h1 : E 1 = 1) (he : E p = 1)
    (hu : U 1 = 1) (hv : U (p+1) = w^p)
    (hd : E (p+1) = conv E (fun j => U (j+1)) p)
    (hf : F p = 0) (hg : F (p+1) = w^p * F 1) :
    conv E F (p+1) = (1 + w^p) * (F 0 + F 1) := by sorry

theorem primeJump (p M : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : p ≤ M)
    (a b : ℕ → ZMod p)
    (hb : ∀ m, b m = a m + if p ≤ m then a (m-p) else 0) :
    primeSum p M b = primeSum p M a - a 0 := by sorry

theorem scaledJump (p M : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : p ≤ M)
    (a b : ℕ → ZMod p) (c : ZMod p)
    (hb : ∀ m, b m = a m + if p ≤ m then c * a (m-p) else 0) :
    primeSum p M b = primeSum p M a - c * a 0 := by sorry

theorem weightedDet {K : Type} [Field K] {R : ℕ}
    (u v : Fin R → K) (hu : ∀ j, u j ≠ 0) (hv : Injective v)
    (A : Matrix (Fin R) (Fin R) K) (hA : ∀ i j, A i j = v j ^ i.val * u j) :
    A.det ≠ 0 := by sorry

theorem descent {K L S A : Type} [Field K] [Field L] [Field S] [CommRing A]
    {R : ℕ} (ι : K →+* L) (η : A →+* L) (σ : A →+* S) (he : Injective η)
    (C : Matrix (Fin R) (Fin R) K) (H : Matrix (Fin R) (Fin R) L)
    (W : Matrix (Fin R) (Fin R) A) (u v : Fin R → S)
    (hu : ∀ j, u j ≠ 0) (hv : Injective v)
    (hw : ∀ i j, σ (W i j) = v j ^ i.val * u j)
    (hc : C.map ι * H = W.map η)
    (b : Fin R → K) (g : Fin R → L) (hg : C.map ι *ᵥ g = ι ∘ b) :
    ∃! f : Fin R → K, C *ᵥ f = b ∧ g = ι ∘ f := by sorry

theorem pole {K : Type} [Field K] [CharZero K] (n d : ℕ) (hn : 0 < n) (hd : d ≤ 1)
    (u a : K) (hu : u ≠ 0) (ha : a ≠ 0) :
    (n:K) * ((n:K)+1-d) * u^2 * a ≠ 0 := by sorry

theorem linearFactor {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (D : V →ₗ[K] V) (z : K) (hz : z ≠ 0) (f g : V) (he : D f - z • f = D (D g)) :
    ∃ h : V, D (D h) = f ∧ D h - z • h = g := by sorry

theorem noTail {K : Type} [Field K] [CharZero K] (γ z : K) (hz : z ≠ 0)
    (s : ℤ) (h g : ℤ →₀ K)
    (ha : ∀ j, drift γ s h j + diff γ (diff γ g) j = 0)
    (hb : ∀ j, diff γ g j - z * g j + (h j - h (j-1)) = 0) :
    h = 0 ∧ g = 0 := by sorry

theorem noConstant {K : Type} [Field K] (a : ℤ → K) (ha : ∀ j, a j ≠ 0)
    (v : ℤ →₀ K) (c : K)
    (he : ∀ j, a j * v j - v (j+1) = if j = 0 then c else 0) :
    v = 0 ∧ c = 0 := by sorry

theorem pivotBijective {K : Type} [Field K] (d : Row K →ₗ[K] Row K) (hd : pivot d) :
    Bijective d := by sorry

theorem basis {K : Type} [Field K] (b : Family K)
    (hb : ∀ i, pivot (diagonal b i)) : Bijective (assemble b) := by sorry

theorem response {K : Type} [Field K] (b : Family K) (φ : ℕ → Series K →ₗ[K] K)
    (ht : ∀ i j x, j < i → b i x j = 0) (hl : localTest φ) (hi : images φ b)
    (x : Series K) (n : ℕ) (hn : 0 < n) :
    φ n (assemble b x) = ∑ i ∈ range n, (n.choose (i+1) : K) * x (i+1) 0 := by sorry

theorem nullspace {K : Type} [Field K] (b : Family K) (φ : ℕ → Series K →ₗ[K] K)
    (ht : ∀ i j x, j < i → b i x j = 0) (hl : localTest φ) (hi : images φ b)
    (f : Series K) (hb : ∀ i, pivot (diagonal b i)) :
    (∀ n, 0 < n → φ n f = 0) ↔
      ∃! x : Series K, assemble b x = f ∧ ∀ i, 0 < i → x i 0 = 0 := by sorry

end StoppingBasisChallenge
