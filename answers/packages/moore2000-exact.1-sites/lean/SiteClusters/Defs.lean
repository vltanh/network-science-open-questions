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
