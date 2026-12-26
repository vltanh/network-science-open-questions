module

public import PercolationEndpoint.Coins

@[expose] public section

open Filter

namespace PercolationEndpoint

/-- The types that recur on an infinite chain communicate by transitions on its tail. -/
theorem recurrent_tail {C : Type*} [Finite C] (c : ℕ → C) :
    ∃ (S : Set C) (N : ℕ), S.Nonempty ∧ (∀ n ≥ N, c n ∈ S) ∧
      ∀ P : C → Prop, (∃ x ∈ S, P x) →
        (∀ n ≥ N, P (c (n+1)) → P (c n)) → ∀ x ∈ S, P x := by
  let S : Set C := {x | ∀ n, ∃ m ≥ n, c m = x}
  have ev : ∀ᶠ n in atTop, ∀ x : C, c n = x → x ∈ S := by
    rw [eventually_all]
    intro x
    by_cases h : x ∈ S
    · exact Eventually.of_forall fun _ _ ↦ h
    · change ¬∀ n, ∃ m ≥ n, c m = x at h
      push Not at h
      obtain ⟨n, hn⟩ := h
      exact eventually_atTop.mpr ⟨n, fun m hm hmx ↦ (hn m hm hmx).elim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  refine ⟨S, N, ⟨c N, hN N le_rfl _ rfl⟩, fun n hn ↦ hN n hn _ rfl, ?_⟩
  rintro P ⟨x, hx, hPx⟩ back y hy
  obtain ⟨m, hm, hy'⟩ := hy N
  obtain ⟨l, hl, hx'⟩ := hx m
  rw [← hy']
  exact Nat.decreasingInduction' (motive := fun j ↦ P (c j))
    (fun j _ hmj ↦ back j (hm.trans hmj)) hl (hx'.symm ▸ hPx)

end PercolationEndpoint
