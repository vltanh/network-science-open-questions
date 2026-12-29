module

public import GraphExtrema.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GraphExtrema

variable {V : Type}

/-- A large subset has a common maximal opposite sum and distance difference. See `lem:profile`. -/
theorem selectProfile {X : Type} [MetricSpace X] (a b c : X) (U : Finset X)
    (R : Finset ℝ) (hR : ∀ x y z : X, dist x z - dist y z ∈ R)
    (m : ℕ) (hm : 3 * R.card * m ≤ U.card) :
    ∃ T ⊆ U, m ≤ T.card ∧ ∃ r ∈ R,
      (∀ z ∈ T, profile a b c r z) ∨ (∀ z ∈ T, profile b c a r z) ∨
      (∀ z ∈ T, profile c a b r z) := by
  let ok (z : X) (p : Fin 3 × ℝ) : Prop :=
    (p.1 = 0 → profile a b c p.2 z) ∧ (p.1 = 1 → profile b c a p.2 z) ∧
    (p.1 = 2 → profile c a b p.2 z)
  have hex (z : X) : ∃ p : Fin 3 × ℝ, p.2 ∈ R ∧ ok z p := by
    by_cases h1 : dist a z + dist b c ≤ dist c z + dist a b
    · by_cases h2 : dist b z + dist a c ≤ dist c z + dist a b
      · exact ⟨(0, _), hR c b z, fun _ => ⟨h1, h2, rfl⟩, by simp, by simp⟩
      · refine ⟨(2, _), hR b a z, by simp, by simp, fun _ => ?_⟩
        refine ⟨?_, ?_, rfl⟩ <;> linarith [dist_comm c a, dist_comm c b, dist_comm b a]
    · by_cases h2 : dist b z + dist a c ≤ dist a z + dist b c
      · refine ⟨(1, _), hR a c z, by simp, fun _ => ?_, by simp⟩
        refine ⟨?_, ?_, rfl⟩ <;> linarith [dist_comm c a, dist_comm c b, dist_comm b a]
      · refine ⟨(2, _), hR b a z, by simp, by simp, fun _ => ?_⟩
        refine ⟨?_, ?_, rfl⟩ <;> linarith [dist_comm c a, dist_comm c b, dist_comm b a]
  choose f hf ho using hex
  let D := (univ : Finset (Fin 3)) ×ˢ R
  have hD (z : X) : f z ∈ D := mem_product.mpr ⟨mem_univ _, hf z⟩
  obtain ⟨⟨i,r⟩, hi, hn⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := U) (f := f) (fun z _ => hD z) ⟨f a, hD a⟩
    (n := m) (by simpa [D] using hm)
  refine ⟨_, filter_subset _ _, hn, r, (mem_product.mp hi).2, ?_⟩
  have ht (z : X) (hz : z ∈ U.filter (fun z => f z = (i,r))) : ok z (i,r) :=
    (mem_filter.mp hz).2 ▸ ho z
  fin_cases i
  · exact .inl fun z hz => (ht z hz).1 rfl
  · exact .inr (.inl fun z hz => (ht z hz).2.1 rfl)
  · exact .inr (.inr fun z hz => (ht z hz).2.2 rfl)

end GraphExtrema
