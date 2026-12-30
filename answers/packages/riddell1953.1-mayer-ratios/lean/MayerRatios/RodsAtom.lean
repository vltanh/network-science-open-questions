module

public import MayerRatios.RodsAtomSum

@[expose] public section

namespace MayerRatios.Rods

open Atomic MeasureTheory
open scoped Classical
noncomputable section

/-- The partition integral over an atomic activity measure is the site polynomial. -/
theorem sitesIntegral {τ : Measure ℝ} (ht : Thresholds 1 τ) (A : Sites)
    (ha : ∀ p ∈ A, 0 ≤ p.2) :
    IsFiniteMeasure (atSites A) ∧ ∀ z : ℂ, grand (atSites A) τ none z = evaluate τ z A := by
  refine ⟨sites_finite A,fun z => ?_⟩
  suffices H : ∀ n : ℕ, ∀ B : Sites, B.length ≤ n → (∀ p ∈ B, 0 ≤ p.2) →
      grand (atSites B) τ none z = evaluate τ z B from H _ A le_rfl ha
  intro n
  induction n with
  | zero =>
    intro B h _
    have he : B = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,atSites,evaluate,no_sites ht]
  | succ n ih =>
    rintro (_ | ⟨⟨s,b⟩,B⟩) h hb
    · simp [atSites,evaluate,no_sites ht]
    have hs : 0 ≤ b := hb (s,b) (List.mem_cons_self ..)
    have ht' (p) (hp : p ∈ B) : 0 ≤ p.2 := hb p (List.mem_cons_of_mem _ hp)
    have hl : B.length ≤ n := Nat.le_of_succ_le_succ h
    let := sites_finite B
    rw [sites_cons,add_site ht _ _ hs,tilt_sites,ih B hl ht',
      ih _ (by simpa using hl) (attenuated_nonneg τ s ht'),evaluate]

end
end MayerRatios.Rods
