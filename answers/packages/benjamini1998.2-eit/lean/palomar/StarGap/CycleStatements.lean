module

public import StarGap.CycleDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open StarGap
namespace StarGapChallenge

theorem parityCover {E : Type} (C F : Finset E) (hF : F ⊆ C) :
    ∑ T ∈ C.powerset, parity C T * hit (F ⊆ T) = hit (F = C) := by sorry

/-- Simultaneous cycle variation for all nonempty path events and all exits.
Raw indicators keep their means and inner products under the reweighting. -/
theorem cycleVariation {E Ω : Type} (C : Finset E) (S : Finset Ω) (w : Ω → ℝ)
    (Q : Finset E → Ω → Prop) (hC : C.Nonempty)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T)) :
    let H := cycleScore C S w Q
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      let W := squareTilt S w H (Q ∅) δ
      (∀ x ∈ S, 0 ≤ W x ∧ 0 < 1+δ*H x) ∧ (∑ x ∈ S, W x = 1) ∧
      (∀ P R : Ω → Prop, cyclePath C S Q P → cyclePath C S Q R →
        (∑ x ∈ S, W x * reweight H δ P x) = eventMass S w P ∧
        (∑ x ∈ S, W x * (reweight H δ P x * reweight H δ R x)) =
          eventMass S w (fun x => P x ∧ R x)) ∧
      (∀ A : Ω → Prop, cycleExit C S Q A → eventMass S W A ≤ eventMass S w A - δ) ∧
      (∀ A : Ω → Prop, (∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → ¬ A x) →
        eventMass S W A = eventMass S w A) := by sorry

end StarGapChallenge
