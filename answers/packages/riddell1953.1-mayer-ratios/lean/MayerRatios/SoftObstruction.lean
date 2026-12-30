module

public import MayerRatios.SoftShift

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft

/-- Theorem `th:robust`. No holomorphic upper continuation of the pressure germ
exists and every shifted Hankel test eventually fails near each narrow gap. -/
theorem softObstruction :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f : Space 1 → ℝ, Repulsive f →
      (∀ x : Space 1, 6 ≤ |x 0| → f x = 0) →
      (∫ t : ℝ in Set.Icc 0 6, |f (fun _ => t) - shell b (fun _ => t)|) < δ →
      (¬ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ ‖z‖ < r} ∧
        ∀ᶠ x : ℝ in 𝓝[>] 0, F x = (physicalPressure f (Real.log x) : ℂ)) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment f (n+j)) k c < 0 := by
  filter_upwards [blocked] with b hb
  obtain ⟨δ,hδ,h⟩ := hb
  refine ⟨δ,hδ,?_⟩
  intro f hf hr hd
  have hu := h f ⟨hf,hr⟩ hd
  refine ⟨hu,fun j => ?_⟩
  by_contra! hn
  exact hu (Slit.upperOfSquares (by decide) hf j hn)

open Jacobi Smoothing

/-- A smooth potential can pass a prescribed finite family of tests
while having a negative square for every shift. -/
theorem smoothTails (J m : ℕ) :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧
      (∀ j ≤ J, ∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (fun n => moment f (n+j)) m c) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment f (n+j)) k c < 0 := by
  obtain ⟨b,⟨δ,hδ,h⟩,h₀,h₁⟩ := (softObstruction.and ((preliminary J m).and
    (show ∀ᶠ b : ℝ in 𝓝[>] 3, b ∈ Set.Ioo 3 6 from Ioo_mem_nhdsGT (by norm_num)))).exists
  have hb := Set.Ioo_subset_Icc_self h₁
  have ht : Tendsto (fun i => mass (shell b) - mass (interaction b i)) atTop (𝓝 0) := by
    simpa using (mass_limit hb).const_sub (mass (shell b))
  obtain ⟨i,hi,hg⟩ := ((ht.eventually (eventually_lt_nhds hδ)).and (simultaneous h₀ hb)).exists
  have hr : ∀ x : Space 1, 6 ≤ |x 0| → interaction b i x = 0 := by
    intro x hx
    refine le_antisymm ((dominated b i x).trans ?_) ((repulsive b i).nonneg x)
    simp [shell,not_lt.mpr hx,show ¬ |x 0| < 3 by linarith]
  have hh := h (interaction b i) (repulsive b i) hr
    ((distance_mass b (repulsive b i) (dominated b i)).trans_lt hi)
  exact ⟨potential b i,smooth b i,compact b i,nonneg b i,even b i,repulsive b i,hg,hh.2⟩

end
end MayerRatios
