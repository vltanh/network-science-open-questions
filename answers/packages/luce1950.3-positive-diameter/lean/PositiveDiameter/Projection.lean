module

public import PositiveDiameter.Core

public section

namespace PositiveDiameter

variable {V W : Type*} {G : V → V → Prop} {H : W → W → Prop} {π : V → W}
  {x y : V} {u v : W} {n t : ℕ}

lemma project_walk (hp : Projection G H π) (hw : Walk G x y t) :
    ∃ s, s ≤ t ∧ Walk H (π x) (π y) s ∧
      (0 < t → s = 0 → ∃ z, H (π x) z ∧ H z (π x)) := by
  induction hw with
  | stop =>
    exact ⟨0, le_rfl, .stop _, by omega⟩
  | @next b c k _ h ih =>
    obtain ⟨s, hs, hw, _⟩ := ih
    obtain ⟨he, ha|ha⟩ := (hp.2.1 _ _).mp h
    · refine ⟨s, by omega, ha ▸ hw, ?_⟩
      intro _ hzero
      subst s
      rw [hw.zero]
      exact hp.2.2 _ _ he ha
    · exact ⟨s+1, by omega, .next hw ha, by omega⟩

lemma lift_walk (hl : Loopless H) (hp : Projection G H π) (hw : Walk H u v t) :
    ∀ a b, π a = u → π b = v → 0 < t → Walk G a b t := by
  induction hw with
  | stop => intro a b _ _ h; omega
  | @next v w k hs h ih =>
    have he : v ≠ w := fun e => hl w (e ▸ h)
    have ha : ∀ a b, π a = v → π b = w → G a b := by
      intro a b a' b'
      apply (hp.2.1 _ _).mpr
      exact ⟨fun e => he (a'.symm.trans ((congrArg π e).trans b')), .inr (by rw [a', b']; exact h)⟩
    intro a b ha' hb' _
    by_cases hk : k = 0
    · subst k
      exact Walk.single (ha a b (ha'.trans hs.zero) hb')
    · obtain ⟨z, hz⟩ := hp.1 v
      exact .next (ih a z ha' hz (by omega)) (ha z b hz hb')

theorem within_projection (hn : 2 ≤ n) (hl : Loopless H) (hp : Projection G H π) :
    Within G n ↔ Within H n := by
  constructor
  · intro h u v
    obtain ⟨a, rfl⟩ := hp.1 u
    obtain ⟨b, rfl⟩ := hp.1 v
    obtain ⟨t, ht, hs, hw⟩ := h a b
    obtain ⟨s, hst, w, hcycle⟩ := project_walk hp hw
    by_cases he : s = 0
    · subst s
      obtain ⟨z, h₁, h₂⟩ := hcycle ht rfl
      have h₂' : H z (π b) := w.zero ▸ h₂
      exact ⟨2, by decide, hn, .next (.single h₁) h₂'⟩
    · exact ⟨s, by omega, by omega, w⟩
  · intro h a b
    obtain ⟨t, ht, hs, hw⟩ := h (π a) (π b)
    exact ⟨t, ht, hs, lift_walk hl hp hw a b rfl rfl ht⟩

theorem exact_projection (hn : 3 ≤ n) (hl : Loopless H) (hp : Projection G H π) :
    Exact G n ↔ Exact H n :=
  and_congr (within_projection (by omega) hl hp)
    (not_congr (within_projection (by omega) hl hp))

theorem twin_projection (hp : Projection G H π) :
    Twins G x y ↔ Twins H (π x) (π y) := by
  have ho : ∀ x y, x = y ∨ G x y ↔ π x = π y ∨ H (π x) (π y) := by
    intro x y
    rw [hp.2.1]
    by_cases h : x = y <;> simp [h]
  have hi : ∀ x y, x = y ∨ G y x ↔ π x = π y ∨ H (π y) (π x) := by
    intro x y
    simpa only [eq_comm (a := y) (b := x), eq_comm (a := π y) (b := π x)] using ho y x
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨z, rfl⟩ := hp.1 v
      rw [← ho, ← ho]
      exact h.1 z
    · intro v
      obtain ⟨z, rfl⟩ := hp.1 v
      rw [← hi, ← hi]
      exact h.2 z
  · intro h
    exact ⟨fun z => (ho _ _).trans ((h.1 (π z)).trans (ho _ _).symm),
      fun z => (hi _ _).trans ((h.2 (π z)).trans (hi _ _).symm)⟩

end PositiveDiameter
