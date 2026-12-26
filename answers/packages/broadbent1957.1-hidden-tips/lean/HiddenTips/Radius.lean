module

public import HiddenTips.Distance

public section

namespace HiddenTips

variable {L n : ℕ} {C D : ℤ → Prop} {U : Atom L → Atom L → Prop}
  {r : ℤ} {x y : Atom L}

private theorem crosses (h : Arrives C U r n x) (m : ℕ) (hle : m ≤ radius r x) :
    Hits C U r m := by
  induction h with
  | start =>
    have : m = 0 := by simpa [radius, height, base] using hle
    exact ⟨_, _, .start, by simp [radius, height, base, this]⟩
  | @step k v w a b u ih =>
    by_cases he : radius r w = m
    · exact ⟨_, _, .step a b u, he⟩
    · have := radius_step b r
      exact ih (by omega)

private def Wet (C : ℤ → Prop) (U : Atom L → Atom L → Prop) (r : ℤ) (v : Atom L) :=
  ∃ k, Arrives C U r k v

private theorem wet_step (h : Wet C U r x) (b : Bond C x y) (u : U x y) :
    Wet C U r y := by
  obtain ⟨k, a⟩ := h
  exact ⟨_, a.step b u⟩

/-- Any visit to a column requires its base. A visit depending on a tip bond
requires an accessible tip in that same column without that bond. -/
private theorem cover (h : Arrives C U r n x) (D : ℤ → Prop) :
    Wet D U r (base L x.1) ∧
      (Wet D U r x ∨ ∃ t, Wet D U r t ∧ t.1 = x.1 ∧ height t = L) := by
  induction h with
  | start => exact ⟨⟨_, .start⟩, Or.inl ⟨_, .start⟩⟩
  | @step k v w a b u ih =>
    obtain ⟨hb,hv⟩ := ih
    rcases b with s | e | e
    · have zv : base L v.1 = v := Prod.ext rfl (Subtype.ext s.1.symm)
      have zw : base L w.1 = w := Prod.ext rfl (Subtype.ext s.2.1.symm)
      rw [zv] at hb
      have hw := wet_step hb (Or.inl s) u
      rw [zw]
      exact ⟨hw, Or.inl hw⟩
    · refine ⟨e.1 ▸ hb, ?_⟩
      rcases hv with h | ⟨t,ht,hi,hh⟩
      · exact Or.inl (wet_step h (Or.inr (Or.inl e)) u)
      · exact Or.inr ⟨t, ht, hi.trans e.1, hh⟩
    · refine ⟨e.1 ▸ hb, Or.inr ?_⟩
      rcases hv with h | ⟨t,ht,hi,hh⟩
      · exact ⟨v, h, e.1, e.2.2.1⟩
      · exact ⟨t, ht, hi.trans e.1, hh⟩

private theorem transfer (h : Hits C U r n) (D : ℤ → Prop) : Hits D U r n := by
  obtain ⟨k, v, hv, hn⟩ := h
  rcases (cover hv D).2 with ⟨j,hj⟩ | ⟨t, ⟨j,hj⟩, hi, hh⟩
  · exact ⟨_, _, hj, hn⟩
  · refine crosses hj _ ?_
    rw [← hn, radius, radius, hi, hh]
    have ⟨a,b⟩ := v.2.property
    unfold height
    omega

theorem invisible (C D : ℤ → Prop) (U : Atom L → Atom L → Prop) (r : ℤ) (n : ℕ) :
    Hits C U r n ↔ Hits D U r n :=
  ⟨fun h ↦ transfer h D, fun h ↦ transfer h C⟩

end HiddenTips
