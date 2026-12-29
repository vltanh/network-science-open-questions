module
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ShortcutLaw

def kernel (F : ℝ⟦X⟧) (c s : ℝ) : ℝ⟦X⟧ :=
  C c * (PowerSeries.exp ℝ).subst (C s * F)

def mass (F T : ℝ⟦X⟧) (n : ℕ) : ℝ := coeff (n+1) (F.subst T)

def N (n : ℕ) := (n:ℝ) + 1

def phase (u w : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  if |x| ≤ Real.pi then Real.exp (N n * u n x) * Real.cos (N n * w n x) else 0

structure Estimates (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a : ℝ) : Prop where
  pos : 0 < a
  cont : ∀ n, Continuous (u n) ∧ Continuous (w n)
  quad : ∀ n x, |u n x - (-(v n/2) * x^2)| ≤ B * |x|^3
  cubic : ∀ n x, |w n x| ≤ B * |x|^3
  peak : ∀ n x, |x| ≤ Real.pi → u n x ≤ -a * x^2

end ShortcutLaw
-- END SHARED DEFINITIONS

open scoped PowerSeries
open ShortcutLaw
open scoped Classical

namespace ShortcutLawChallenge

theorem atZero (T F : ℝ⟦X⟧) (hT : constantCoeff T = 0) :
    coeff 0 (F.subst T) = coeff 0 F := by sorry

theorem peel (T R G : ℝ⟦X⟧) (a : ℝ) (h : T = X * R.subst T) (n : ℕ) :
    coeff (n+1) ((X*G+C a).subst T) = coeff n ((G*R).subst T) := by sorry

theorem step (G R : ℝ⟦X⟧) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) ((G + X * derivative G) * R^(n+2)) =
      ((n : ℝ)+2) * coeff n (derivative (G*R) * R^(n+1)) := by sorry

theorem lagrange (T R F : ℝ⟦X⟧) (h : T = X * R.subst T) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) (F.subst T) = coeff n (derivative F * R^(n+1)) := by sorry

theorem derivativeKernel (F : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0) :
    derivative (kernel F c s) = C s * derivative F * kernel F c s := by sorry

theorem compound (F T : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0)
    (h : T = X * (kernel F c s).subst T) (n : ℕ) :
    N n * s * mass F T n = coeff (n+1) ((kernel F c s)^(n+1)) := by sorry

theorem pole (χ μ : ℝ → ℝ) (p d : ℝ) (hd : 0 < d) (hc : ContinuousAt χ p)
    (ht : μ p = 1) (hm : HasDerivAt μ d p) :
    Tendsto (fun x => (p-x) * (χ x / (1-μ x))) (𝓝[<] p) (𝓝 (χ p / d)) := by sorry

theorem expansion (f : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B b : ℝ)
    (he : ∀ n x, |f n x - (v n * x^2)| ≤ B * |x|^3)
    (hv : Tendsto v atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun n => N n * f n (x / Real.sqrt (N n))) atTop (𝓝 (b * x^2)) := by sorry

theorem pointwise (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a b : ℝ)
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun n => phase u w n (x / Real.sqrt (N n))) atTop
      (𝓝 (Real.exp (-(b/2) * x^2))) := by sorry

theorem gaussian (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a b : ℝ)
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => Real.sqrt (N n) * ∫ x, phase u w n x) atTop
      (𝓝 (Real.sqrt (Real.pi / (b/2)))) := by sorry

theorem tilted (F T : ℕ → ℝ⟦X⟧) (c s I : ℕ → ℝ) (u w : ℕ → ℝ → ℝ)
    (v : ℕ → ℝ) (B a b r : ℝ) (hf : ∀ n, constantCoeff (F n) = 0)
    (h : ∀ n, T n = X * (kernel (F n) (c n) (s n)).subst (T n))
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b))
    (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r))
    (hi : ∀ n, 2 * Real.pi * Real.exp (N n * I n) *
        coeff (n+1) ((kernel (F n) (c n) (s n))^(n+1)) = ∫ x, phase u w n x) :
    Tendsto (fun n => N n * Real.sqrt (N n) * Real.exp (N n * I n) * mass (F n) (T n) n)
      atTop (𝓝 (Real.sqrt (Real.pi / (b/2)) / (2 * Real.pi * r))) := by sorry

end ShortcutLawChallenge
