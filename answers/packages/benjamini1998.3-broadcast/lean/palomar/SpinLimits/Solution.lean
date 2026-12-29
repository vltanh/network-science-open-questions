module

public import SpinLimits.Variance

public section
open Finset Filter Topology
open SpinLimits
open scoped Classical

namespace SpinLimitsChallenge

theorem refineCell (s : Finset ℕ) (mass spin : ℝ) (w a y : ℕ → ℝ)
    (hm : layer s w a = mass) :
    layer s w y - mass*spin = layer s w (fun i => y i - a i * spin) := by
  exact SpinLimits.refineCell s mass spin w a y hm

theorem orthogonal (s : Finset ℕ) (w v : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K i j = if i = j then v i else 0) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) = ∑ i ∈ s, (w i)^2 * v i := by
  exact SpinLimits.orthogonal s w v K hK

theorem lengthKernel (t x y : ℝ) :
    overlap t x y = max (t - |x-y|) 0 := by
  exact SpinLimits.lengthKernel t x y

theorem decayRate (b l : ℝ) (hb : 0 < b) (hl : b < l^2) :
    0 < b/l^2 ∧ b/l^2 < 1 := by
  exact SpinLimits.decayRate b l hb hl

theorem nonGaussian (M : ℝ → ℝ) (v : ℝ) (hv : 0 < v) (hm : Thin M) :
    ¬ ∀ t : ℝ, 0 < t → M t = v*t^2/2 := by
  exact SpinLimits.nonGaussian M v hv hm

theorem zoom (b : ℝ) (hb : 1 < b) :
    Tendsto (mesh b) atTop (𝓝[≠] (0:ℝ)) ∧
    Tendsto (fun n => -mesh b n) atTop (𝓝[≠] (0:ℝ)) := by
  exact SpinLimits.zoom b hb

theorem quotients (F : ℝ → ℝ) (b : ℝ) (hb : 1 < b) (hf : DifferentiableAt ℝ F 1) :
    Tendsto (fun n => rightQ F (mesh b n)) atTop (𝓝 (deriv F 1)) ∧
    Tendsto (fun n => leftQ F (mesh b n)) atTop (𝓝 (deriv F 1)) := by
  exact SpinLimits.quotients F b hb hf

theorem cylinders (F : ℝ → ℝ) (h : Concentrated F) :
    ¬ DifferentiableAt ℝ F 1 := by
  exact SpinLimits.cylinders F h

theorem hinge (F : ℝ → ℝ) (A B C h : ℝ) (hh : 0 < h)
    (hf : ∀ t ∈ Set.Icc (1-h) (1+h), F t = A + B*t + C*max (1-t) 0) :
    rightQ F h - leftQ F h = C := by
  exact SpinLimits.hinge F A B C h hh hf

theorem kink (F : ℝ → ℝ) (h : Corner F) :
    ¬ DifferentiableAt ℝ F 1 := by
  exact SpinLimits.kink F h

theorem notPower (V : ℝ → ℝ) (p C : ℝ) (h : Obstruction V) :
    ¬ ∀ t : ℝ, 0 < t → V t = C*t^p := by
  exact SpinLimits.notPower V p C h

theorem oscillation (V : ℝ → ℝ) (p : ℝ) (h : Obstruction V) :
    ∃ t : ℝ, 0 < t ∧ V t / t^p ≠ V 1 := by
  exact SpinLimits.oscillation V p h

theorem divergent (V : ℝ → ℝ) (p : ℝ) (h : Obstruction V)
    (u : ℕ → ℝ)
    (hu : ∀ t : ℝ, 0 < t → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n => u (k n)) atTop (𝓝 (V t / t^p))) :
    ¬ ∃ c : ℝ, Tendsto u atTop (𝓝 c) := by
  exact SpinLimits.divergent V p h u hu

end SpinLimitsChallenge
