module

public import CliqueSubdivisions.Orthants

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Bare

theorem prefix_prob (n m : ℕ) (E : EdgeSet n → Prop) :
    prob (prefixMass n m) E = prob uniformOrder (fun π : Ordering n => E (reveal π m)) := by
  calc
    _ = ∑ S : EdgeSet n, ∑ π : Ordering n,
        if reveal π m = S then (if E S then uniformOrder π else 0) else 0 := by
      apply sum_congr rfl
      intro S _
      by_cases he : E S
      · simp only [he,ite_true,prefixMass,prob]
        apply sum_congr rfl
        intro π _
        by_cases h : reveal π m = S <;> simp [h]
      simp [he]
    _ = _ := by
      rw [sum_comm]
      simp [prob]

theorem prefix_nonneg (n m : ℕ) (S : EdgeSet n) : 0 ≤ prefixMass n m S := by
  exact prob_nonneg uniform_nonneg _

theorem prefix_sum (n m : ℕ) : ∑ S, prefixMass n m S = 1 := by
  simpa only [prob,ite_true,uniform_sum] using prefix_prob n m (fun _ => True)

theorem prefix_card (n m : ℕ) (S T : EdgeSet n) (he : S.card = T.card) :
    prefixMass n m S = prefixMass n m T := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq S T he
  rw [map_eq_image] at hσ
  change S.image σ = T at hσ
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro π
  simp only [show (Equiv.mulLeft σ) π = σ * π from rfl,reveal_mul,← hσ,uniformOrder,
    (image_injective σ.injective).eq_iff]
  by_cases h : reveal π m = S <;> simp [h]

end Bare
end CliqueSubdivisions
