module

public import StarCorners.Classification

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace StarCorners

/-- An eigenvector satisfying the forbidden projection tests gives a copy of the normal pair. See `thm:finite`. -/
theorem finiteTest {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : Module.End ℂ V) (U : Submodule ℂ V) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (hq : ∀ x, Q (Q x) = Q x) (v : V) (hv : P v = v) :
    (v ∈ U ∧ Q v ∈ U ∧ P (Q v) = c • v) ↔
    (∃ w ∈ U, v ∈ U ∧ P w = 0 ∧ Q v = c • v + (c * (1-c)) • w ∧
      Q w = v + (1-c) • w) := by
  constructor
  · rintro ⟨hu, hqu, he⟩
    let d := c * (1 - c)
    have hd : d ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr ho.symm)
    let w := d⁻¹ • (Q v - c • v)
    have hw : d • w = Q v - c • v := smul_inv_smul₀ hd _
    have hu' : w ∈ U := U.smul_mem _ (U.sub_mem hqu (U.smul_mem _ hu))
    refine ⟨w,hu', hu, ?_, ?_, ?_⟩
    · simp [w,he,hv]
    · change Q v = c • v + d • w
      rw [hw]
      abel
    · have ee : d • Q w = d • (v + (1-c) • w) := by
        rw [← map_smul, hw, map_sub, hq, map_smul, smul_add, smul_comm d (1-c), hw]
        dsimp [d]
        module
      simpa only [inv_smul_smul₀ hd] using congrArg (fun x => d⁻¹ • x) ee
  · rintro ⟨w,hw,hu,hpw,hqv,_⟩
    refine ⟨hu, ?_, ?_⟩
    · rw [hqv]
      exact U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hw)
    · simp [hqv,hv,hpw]

end StarCorners
