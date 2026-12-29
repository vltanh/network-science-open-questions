module
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset PowerSeries
open scoped PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SiteClusters

def base (a q : ℝ) : ℝ⟦X⟧ :=
  C a * (rescale q) (invOneSubPow ℝ 2).val * X

def scaled (s : ℝ) := rescale s (PowerSeries.exp ℝ)

def prim (s : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun j => if j = 0 then 0 else s^(j-1) / (j.factorial : ℝ)

def kernel (F : ℝ⟦X⟧) (c s : ℝ) : ℝ⟦X⟧ := C c * (scaled s).subst F

def equation (p q s : ℝ) (H : ℝ⟦X⟧) :=
  H = C (1-p) + (base (p*(1-q)^2) q).subst
    (X * (C (Real.exp (-s*p)) * (scaled s).subst (H-C (1-p))) : ℝ⟦X⟧)

def term (a q s : ℝ) (n j : ℕ) : ℝ :=
  ((n*s)^j / ((j+1).factorial : ℝ)) * (a^(j+1) * q^(n-(j+1)) *
    (Nat.choose (n+j) (n-(j+1)) : ℝ))

def siteMass (p q s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1-p else Real.exp (-s*p)^n * ∑ j ∈ range n, term (p*(1-q)^2) q s n j

end SiteClusters
-- END SHARED DEFINITIONS

open scoped PowerSeries
open SiteClusters
open scoped Classical

namespace SiteClustersChallenge

theorem atZero (T F : ℝ⟦X⟧) (hT : constantCoeff T = 0) :
    coeff 0 (F.subst T) = coeff 0 F := by sorry

theorem peel (T R G : ℝ⟦X⟧) (a : ℝ) (h : T = X * R.subst T) (n : ℕ) :
    coeff (n+1) ((X*G+C a).subst T) = coeff n ((G*R).subst T) := by sorry

theorem step (G R : ℝ⟦X⟧) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) ((G + X * derivative G) * R^(n+2)) =
      ((n : ℝ)+2) * coeff n (derivative (G*R) * R^(n+1)) := by sorry

theorem lagrange (T R F : ℝ⟦X⟧) (h : T = X * R.subst T) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) (F.subst T) = coeff n (derivative F * R^(n+1)) := by sorry

theorem primitive (s : ℝ) : derivative (prim s) = scaled s := by sorry

theorem powers (F : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0) (m : ℕ) :
    (kernel F c s)^m = C (c^m) * (scaled (m*s)).subst F := by sorry

theorem compound (F T : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0)
    (h : T = X * (kernel F c s).subst T) (n : ℕ) :
    coeff (n+1) (F.subst T) = c^(n+1) * coeff (n+1) ((prim ((n+1 : ℕ)*s)).subst F) := by sorry

theorem convolution (a q : ℝ) (n j : ℕ) :
    coeff n ((base a q)^(j+1)) =
      if j+1 ≤ n then a^(j+1) * q^(n-(j+1)) * (Nat.choose (n+j) (n-(j+1)) : ℝ) else 0 := by sorry

theorem summation (a q s : ℝ) (n : ℕ) :
    coeff n ((prim (n*s)).subst (base a q)) = ∑ j ∈ range n, term a q s n j := by sorry

theorem distribution (p q s : ℝ) (H : ℝ⟦X⟧) (h : equation p q s H) (n : ℕ) :
    coeff n H = siteMass p q s n := by sorry

end SiteClustersChallenge
