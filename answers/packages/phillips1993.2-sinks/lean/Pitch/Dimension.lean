module

public import Pitch.Sparse

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


/-- Linear tests suffice to bound the dimension of the supported field space. See `thm:rank`. -/
theorem supportedRank {E I : Type} [Fintype E] [Fintype I]
    (F : (E → ℝ) → Prop) (a b x : E → ℝ) (ho : sparseOpt F a b x)
    (S : Submodule ℝ (E → ℝ)) (T : (E → ℝ) →ₗ[ℝ] (I → ℝ))
    (hs : ∀ q ∈ S, inside x q)
    (hf : ∀ q ∈ S, T q = 0 → ∀ t : ℝ, F (fun e => x e + t * q e)) :
    Module.finrank ℝ S ≤ Fintype.card I := by
  let L := T.comp S.subtype
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    apply Subtype.ext
    exact rigidity F a b x q ho (hs q q.property) (hf q q.property hq)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

/-- A bound for the number of chains and isolated cycles. See `lem:chains`. -/
theorem chainCount (b c m h : ℕ) (degree : 3*b ≤ 2*m)
    (rank : m+c ≤ h+b) : m+c ≤ 3*h := by
  omega

end Pitch
