module

public import MayerRatios.SoftDefs
public import MayerRatios.SoftVolumeLaplace

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

namespace Ordered

lemma free_step (f : Space 1 → ℝ) (hr : 0 < r) (n : ℕ) :
    walk f r (n+1) (fun _ => 1) = r⁻¹ * walk f r n (gap f) := by
  have hu (y : ℝ) : place f (fun _ => 1) y = gap f := by
    funext t
    rw [place, mul_one]
  rw [walk]
  simp only [hu, mul_one, integral_mul_const]
  rw [← integral_indicator measurableSet_Ici]
  exact congrArg (· * walk f r n (gap f)) (tail_integral hr)

lemma free_identity (f : Space 1 → ℝ) (r : ℝ) (n : ℕ) :
    scaled f r (fun _ => 1) n = (Set.Ici 0).indicator (fun L : ℝ =>
      Real.exp (-r*L) * gasCoeff f (sectionBox L) n) := by
  funext L
  rw [scaled, free_coeff, Gap.tailExp, Set.indicator_mul_left]

end Ordered

/-- Equation `eq:softsum`, coefficient form. Integrate particles from left to right
with the product of all interactions with the earlier particles in the state. -/
theorem transform (hf : Law f) (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun L : ℝ => Real.exp (-r*L) * gasCoeff f (sectionBox L) (n+1))
      (Set.Ici 0) ∧
    (∫ L : ℝ in Set.Ici 0, Real.exp (-r*L) * gasCoeff f (sectionBox L) (n+1)) =
      (r^2)⁻¹ * walk f r n (gap f) := by
  obtain ⟨hi,_,he⟩ := Ordered.laplace hf hr (n+1) Ordered.vacant
  rw [Ordered.free_identity, integrable_indicator_iff measurableSet_Ici] at hi
  rw [Ordered.free_identity, integral_indicator measurableSet_Ici, Ordered.free_step f hr,
    ← mul_assoc, ← sq, inv_pow] at he
  exact ⟨hi,he⟩

end
end MayerRatios.Soft
