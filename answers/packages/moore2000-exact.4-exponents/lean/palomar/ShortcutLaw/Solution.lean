module

public import ShortcutLaw.Limit

public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open ShortcutLaw
open scoped Classical

namespace ShortcutLawChallenge

theorem atZero (T F : ℝ⟦X⟧) (hT : constantCoeff T = 0) :
    coeff 0 (F.subst T) = coeff 0 F := by
  exact ShortcutLaw.atZero T F hT

theorem peel (T R G : ℝ⟦X⟧) (a : ℝ) (h : T = X * R.subst T) (n : ℕ) :
    coeff (n+1) ((X*G+C a).subst T) = coeff n ((G*R).subst T) := by
  exact ShortcutLaw.peel T R G a h n

theorem step (G R : ℝ⟦X⟧) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) ((G + X * derivative G) * R^(n+2)) =
      ((n : ℝ)+2) * coeff n (derivative (G*R) * R^(n+1)) := by
  exact ShortcutLaw.step G R n

theorem lagrange (T R F : ℝ⟦X⟧) (h : T = X * R.subst T) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) (F.subst T) = coeff n (derivative F * R^(n+1)) := by
  exact ShortcutLaw.lagrange T R F h n

theorem derivativeKernel (F : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0) :
    derivative (kernel F c s) = C s * derivative F * kernel F c s := by
  exact ShortcutLaw.derivativeKernel F c s hf

theorem compound (F T : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0)
    (h : T = X * (kernel F c s).subst T) (n : ℕ) :
    N n * s * mass F T n = coeff (n+1) ((kernel F c s)^(n+1)) := by
  exact ShortcutLaw.compound F T c s hf h n

theorem pole (χ μ : ℝ → ℝ) (p d : ℝ) (hd : 0 < d) (hc : ContinuousAt χ p)
    (ht : μ p = 1) (hm : HasDerivAt μ d p) :
    Tendsto (fun x => (p-x) * (χ x / (1-μ x))) (𝓝[<] p) (𝓝 (χ p / d)) := by
  exact ShortcutLaw.pole χ μ p d hd hc ht hm

theorem expansion (f : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B b : ℝ)
    (he : ∀ n x, |f n x - (v n * x^2)| ≤ B * |x|^3)
    (hv : Tendsto v atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun n => N n * f n (x / Real.sqrt (N n))) atTop (𝓝 (b * x^2)) := by
  exact ShortcutLaw.expansion f v B b he hv x

theorem pointwise (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a b : ℝ)
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun n => phase u w n (x / Real.sqrt (N n))) atTop
      (𝓝 (Real.exp (-(b/2) * x^2))) := by
  exact ShortcutLaw.pointwise u w v B a b he hv x

theorem gaussian (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a b : ℝ)
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => Real.sqrt (N n) * ∫ x, phase u w n x) atTop
      (𝓝 (Real.sqrt (Real.pi / (b/2)))) := by
  exact ShortcutLaw.gaussian u w v B a b he hv

theorem tilted (F T : ℕ → ℝ⟦X⟧) (c s I : ℕ → ℝ) (u w : ℕ → ℝ → ℝ)
    (v : ℕ → ℝ) (B a b r : ℝ) (hf : ∀ n, constantCoeff (F n) = 0)
    (h : ∀ n, T n = X * (kernel (F n) (c n) (s n)).subst (T n))
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b))
    (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r))
    (hi : ∀ n, 2 * Real.pi * Real.exp (N n * I n) *
        coeff (n+1) ((kernel (F n) (c n) (s n))^(n+1)) = ∫ x, phase u w n x) :
    Tendsto (fun n => N n * Real.sqrt (N n) * Real.exp (N n * I n) * mass (F n) (T n) n)
      atTop (𝓝 (Real.sqrt (Real.pi / (b/2)) / (2 * Real.pi * r))) := by
  exact ShortcutLaw.tilted F T c s I u w v B a b r hf h he hv hr hs hi

end ShortcutLawChallenge
