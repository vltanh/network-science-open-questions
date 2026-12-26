module

public import OddDiameter.Long

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {E : Finset (V × V)} {W : Finset V} {v : V} {e : V × V}

/-- Directed arcs incident at v, counted once each. -/
noncomputable def incident (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  E.filter fun e => e.1 = v ∨ e.2 = v

noncomputable def leaves (W : Finset V) (E : Finset (V × V)) : Finset V :=
  W.filter fun v => (incident E v).card ≤ 1

lemma mem_incident : e ∈ incident E v ↔ e ∈ E ∧ (e.1 = v ∨ e.2 = v) := mem_filter

lemma mem_leaves : v ∈ leaves W E ↔ v ∈ W ∧ (incident E v).card ≤ 1 := mem_filter

lemma no_leaves (h : ¬ (leaves W E).Nonempty) : W.card ≤ E.card := by
  have h₁ : W.card * 2 ≤ ∑ v ∈ W, (incident E v).card := by
    rw [← sum_const_nat (s := W) (m := 2) (f := fun _ => 2) (fun _ _ => rfl)]
    apply sum_le_sum
    intro v hv
    by_contra! hh
    exact h ⟨v, mem_leaves.mpr ⟨hv, by omega⟩⟩
  have h₂ : (∑ v ∈ W, (incident E v).card) ≤ E.card * 2 := by
    unfold incident
    simp_rw [card_filter]
    rw [sum_comm]
    have ht := sum_const_nat (s := E) (m := 2) (f := fun _ => 2) (fun _ _ => rfl)
    rw [← ht]
    refine sum_le_sum fun p _ => ?_
    rw [← card_filter]
    apply le_trans _ (show (#{p.1, p.2} : ℕ) ≤ 2 by
      have := card_insert_le p.1 ({p.2} : Finset V)
      rw [card_singleton] at this
      exact this)
    apply card_le_card
    intro z hz
    obtain ⟨_, h|h⟩ := mem_filter.mp hz
    · exact mem_insert.mpr (.inl h.symm)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr h.symm))
  omega

private lemma isolate {f : V → V} (hv : v ∈ W)
    (h : incident E v = ∅) (hf : ∀ x ∈ W.erase v, f x ∈ W.erase v)
    (hl : ∀ e ∈ E, f e.1 = f e.2)
    (hc : (W.erase v).card ≤ E.card + ((leaves (W.erase v) E).image f).card) :
    ∃ g : V → V, (∀ x ∈ W, g x ∈ W) ∧ (∀ e ∈ E, g e.1 = g e.2) ∧
      W.card ≤ E.card + ((leaves W E).image g).card := by
  let g := fun x => if x = v then v else f x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u hu
    by_cases he : u = v
    · simpa [g, he] using hv
    · simpa [g, he] using (mem_erase.mp (hf u (mem_erase.mpr ⟨he, hu⟩))).2
  · intro e he
    have hh : ¬ (e.1 = v ∨ e.2 = v) := by
      intro hx
      have : e ∈ incident E v := mem_incident.mpr ⟨he, hx⟩
      simp [h] at this
    simp [g, (not_or.mp hh).1, (not_or.mp hh).2, hl e he]
  · have hn : v ∉ (leaves (W.erase v) E).image f := by
      intro hw
      obtain ⟨u, hu, he⟩ := mem_image.mp hw
      exact (mem_erase.mp (hf _ (mem_leaves.mp hu).1)).1 he
    have hs : insert v ((leaves (W.erase v) E).image f) ⊆ (leaves W E).image g := by
      intro z hz
      rcases mem_insert.mp hz with he|hm
      · subst z
        exact mem_image.mpr ⟨v, mem_leaves.mpr ⟨hv, by simp [h]⟩, by simp [g]⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
        obtain ⟨hm, he⟩ := mem_leaves.mp hu
        obtain ⟨hn, hw⟩ := mem_erase.mp hm
        exact mem_image.mpr ⟨u, mem_leaves.mpr ⟨hw, he⟩, by simp [g, hn]⟩
    have ht := card_le_card hs
    rw [card_insert_of_notMem hn] at ht
    rw [card_erase_of_mem hv] at hc
    omega

private lemma attach {f : V → V} {u : V} (hv : v ∈ W) (hu : u ∈ W) (hne : u ≠ v)
    (he : e = (v,u) ∨ e = (u,v)) (h : incident E v = {e})
    (hf : ∀ x ∈ W.erase v, f x ∈ W.erase v)
    (hl : ∀ a ∈ E.erase e, f a.1 = f a.2)
    (hc : (W.erase v).card ≤ (E.erase e).card +
      ((leaves (W.erase v) (E.erase e)).image f).card) :
    ∃ g : V → V, (∀ x ∈ W, g x ∈ W) ∧ (∀ a ∈ E, g a.1 = g a.2) ∧
      W.card ≤ E.card + ((leaves W E).image g).card := by
  let g := fun x => if x = v then f u else f x
  have hg : g v = f u := by simp [g]
  have hm : e ∈ E := (mem_incident.mp (show e ∈ incident E v by simp [h])).1
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hh : x = v
    · rw [hh, hg]
      exact (mem_erase.mp (hf _ (mem_erase.mpr ⟨hne, hu⟩))).2
    · simpa [g, hh] using (mem_erase.mp (hf _ (mem_erase.mpr ⟨hh, hx⟩))).2
  · intro a ha
    by_cases hh : a = e
    · rcases he with he|he <;> simp [hh, he, g]
    · have hn : ¬ (a.1 = v ∨ a.2 = v) := by
        intro hz
        have : a ∈ incident E v := mem_incident.mpr ⟨ha, hz⟩
        rw [h, mem_singleton] at this
        exact hh this
      simp [g, (not_or.mp hn).1, (not_or.mp hn).2, hl a (mem_erase.mpr ⟨hh, ha⟩)]
  · have hs : (leaves (W.erase v) (E.erase e)).image f ⊆ (leaves W E).image g := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨hw, hi⟩ := mem_leaves.mp hx
      obtain ⟨hn, hW⟩ := mem_erase.mp hw
      by_cases hh : x = u
      · exact mem_image.mpr ⟨v, mem_leaves.mpr ⟨hv, by simp [h]⟩, by rw [hh, hg]⟩
      have hs' : incident E x ⊆ incident (E.erase e) x := by
        intro a ha
        obtain ⟨hm', ha'⟩ := mem_incident.mp ha
        refine mem_incident.mpr ⟨mem_erase.mpr ⟨?_, hm'⟩, ha'⟩
        intro ha
        rcases he with he|he <;> simp [ha, he, Ne.symm hn, Ne.symm hh] at ha'
      exact mem_image.mpr ⟨x, mem_leaves.mpr ⟨hW, (card_le_card hs').trans hi⟩,
        by simp [g, hn]⟩
    have ht := card_le_card hs
    have hp := card_pos.mpr ⟨e, hm⟩
    rw [card_erase_of_mem hv, card_erase_of_mem hm] at hc
    omega

theorem leaf_labels (W : Finset V) (E : Finset (V × V))
    (ha : ∀ a ∈ E, a.1 ∈ W ∧ a.2 ∈ W ∧ a.1 ≠ a.2) :
    ∃ g : V → V, (∀ x ∈ W, g x ∈ W) ∧ (∀ a ∈ E, g a.1 = g a.2) ∧
      W.card ≤ E.card + ((leaves W E).image g).card := by
  induction W using Finset.strongInductionOn generalizing E with
  | _ W ih =>
    by_cases h : (leaves W E).Nonempty
    · obtain ⟨v, hv⟩ := h
      obtain ⟨hv, hi⟩ := mem_leaves.mp hv
      by_cases hh : incident E v = ∅
      · have ht : ∀ a ∈ E, a.1 ∈ W.erase v ∧ a.2 ∈ W.erase v ∧ a.1 ≠ a.2 := by
          intro a hm
          obtain ⟨h₁, h₂, h₃⟩ := ha a hm
          have hn : ¬ (a.1 = v ∨ a.2 = v) := by
            intro hx
            have : a ∈ incident E v := mem_incident.mpr ⟨hm, hx⟩
            simp [hh] at this
          exact ⟨mem_erase.mpr ⟨(not_or.mp hn).1, h₁⟩, mem_erase.mpr ⟨(not_or.mp hn).2, h₂⟩, h₃⟩
        obtain ⟨f, hf, hl, hc⟩ := ih _ (erase_ssubset hv) E ht
        exact isolate hv hh hf hl hc
      · obtain ⟨e, he⟩ := card_eq_one.mp (show (incident E v).card = 1 by
          have := card_pos.mpr (ne_empty_iff_nonempty.mp hh)
          omega)
        have ht : ∀ a ∈ E.erase e, a.1 ∈ W.erase v ∧ a.2 ∈ W.erase v ∧ a.1 ≠ a.2 := by
          intro a hm
          obtain ⟨h₀, hm⟩ := mem_erase.mp hm
          obtain ⟨h₁, h₂, h₃⟩ := ha a hm
          have hn : ¬ (a.1 = v ∨ a.2 = v) := by
            intro hx
            have : a ∈ incident E v := mem_incident.mpr ⟨hm, hx⟩
            rw [he, mem_singleton] at this
            exact h₀ this
          exact ⟨mem_erase.mpr ⟨(not_or.mp hn).1, h₁⟩, mem_erase.mpr ⟨(not_or.mp hn).2, h₂⟩, h₃⟩
        obtain ⟨f, hf, hl, hc⟩ := ih _ (erase_ssubset hv) _ ht
        obtain ⟨hm, hx⟩ := mem_incident.mp (show e ∈ incident E v by simp [he])
        obtain ⟨h₁, h₂, h₃⟩ := ha e hm
        rcases hx with hx|hx
        · subst v
          exact attach hv h₂ h₃.symm (.inl rfl) he hf hl hc
        · subst v
          exact attach hv h₁ h₃ (.inr rfl) he hf hl hc
    · by_cases hn : W.Nonempty
      · obtain ⟨v, hv⟩ := hn
        exact ⟨fun _ => v, fun _ _ => hv, fun _ _ => rfl, by have := no_leaves h; omega⟩
      · rw [not_nonempty_iff_eq_empty.mp hn] at ha ⊢
        exact ⟨id, by simp, fun e he => by simpa using (ha e he).1, by simp⟩

end OddDiameter
