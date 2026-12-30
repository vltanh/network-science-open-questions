module

public import MayerRatios.EqualKernel
public import MayerRatios.StrictRod
public import MayerRatios.Rods

@[expose] public section

namespace MayerRatios.Equal

open Finset Filter Topology MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

/-- Equivalent equality cases in the coefficient, growth and critical pressure bounds. -/
theorem rodEquality
    (hRigidity : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f →
      rooted f 2 = 9/8 →
      d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
        f x = if |x i| < mass f / 2 then (1:ℝ) else 0)
    (hPressure : ∀ {a : ℝ}, 0 < a →
      let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
      let q := edgePressure u
      (∀ x : ℝ, 0 ≤ x → x < 2 / Real.exp 1 →
        q x = x * Real.exp (q x / 2) ∧ x * stepSeries u x * (1-q x/2) = q x) ∧
      q (2 / Real.exp 1) = 2)
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let eq := d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
      f x = if |x i| < mass f / 2 then (1:ℝ) else 0
    (rooted f 2 = 9/8 ↔ eq) ∧
    (growth f = Real.exp 1 / 2 ↔ eq) ∧
    (edgePressure (rooted f) (growth f)⁻¹ = 2 ↔ eq) := by
  intro eq
  have hrod : eq → rooted f 2 = 9/8 ∧ growth f = Real.exp 1 / 2 ∧
      edgePressure (rooted f) (growth f)⁻¹ = 2 := by
    rintro ⟨rfl,he⟩
    have hm : 0 < mass f := hf.pos
    have hp : 0 < mass f / 2 := by positivity
    obtain ⟨hg,_,hc,hr⟩ := hardRods hp
    have hu := rooted_congr hf hg (he 0)
    have hμ : growth f = Real.exp 1 / 2 := by
      rw [← hr,growth,growth,hu]
    refine ⟨?_,hμ,?_⟩
    · rw [hu,hc]
      norm_num [Nat.factorial]
    · rw [hμ,inv_div,hu]
      exact (hPressure hp).2
  have hstrict : ¬eq → Real.exp 1 / 2 < growth f ∧
      edgePressure (rooted f) (growth f)⁻¹ < 2 := by
    intro h
    exact strictRod hd hf (lt_of_le_of_ne (initialGrowth hd hf).2.2
      (fun e => h (hRigidity hd hf e.symm)))
  refine ⟨⟨hRigidity hd hf,fun h => (hrod h).1⟩,
    ⟨fun h => ?_,fun h => (hrod h).2.1⟩,⟨fun h => ?_,fun h => (hrod h).2.2⟩⟩
  · by_contra hn
    exact (hstrict hn).1.ne' h
  · by_contra hn
    exact (hstrict hn).2.ne h

end
end MayerRatios.Equal
