module

public import MayerRatios.SoftPath
public import MayerRatios.SmoothFailure

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

open Jacobi Smoothing

lemma distance_mass (b : ℝ) (hf : Repulsive f) (hle : f ≤ shell b) :
    distance b f ≤ mass (shell b) - mass f := by
  let u := fun x => shell b x - f x
  have hi : Integrable u volume := (gas_shell b).integrable.sub hf.integrable
  have hv := (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have ha := (hv.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he := hv.integral_comp' u
  rw [MeasurableEquiv.funUnique_symm_apply] at he ha
  change (∫ y : ℝ, u (fun _ => y)) = _ at he
  have hh : distance b f = ∫ y : ℝ in Set.Icc 0 6, u (fun _ => y) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    exact (abs_of_nonpos (sub_nonpos.mpr (hle _))).trans (neg_sub _ _)
  rw [hh,mass,mass,← integral_sub (gas_shell b).integrable hf.integrable]
  exact (setIntegral_le_integral (f := fun y : ℝ => u (fun _ => y)) ha
    (.of_forall fun y => sub_nonneg.mpr (hle _))).trans_eq he

lemma simultaneous {J m : ℕ} (h : ∀ j ≤ J, good (fun n => moment (shell b) (n+j)) m)
    (hb : b ∈ Set.Icc (3:ℝ) 6) :
    ∀ᶠ i in atTop, ∀ j ≤ J, good (fun n => moment (interaction b i) (n+j)) m := by
  change ∀ᶠ i in atTop, ∀ j ∈ Set.Iic J, _
  apply (eventually_all_finite (Set.finite_Iic J)).mpr
  intro j hj
  have ht : Tendsto (fun i => fun n => moment (interaction b i) (n+j)) atTop
      (𝓝 (fun n : ℕ => moment (shell b) (n+j))) :=
    tendsto_pi_nhds.mpr fun n => ordered_moment_limit (by decide) (gas_shell b)
      (repulsive b) (dominated b) (mass_limit hb) (n+j)
  exact ht.eventually ((open_good (u := id) continuous_apply m).eventually_mem (h j hj))

lemma preliminary (J m : ℕ) : ∀ᶠ b : ℝ in 𝓝[>] 3,
    ∀ j ≤ J, good (fun n => moment (shell b) (n+j)) m := by
  change ∀ᶠ b : ℝ in 𝓝[>] 3, ∀ j ∈ Set.Iic J, _
  exact (eventually_all_finite (Set.finite_Iic J)).mpr (fun j _ => fixedShiftPasses j m)

end
end MayerRatios.Soft
