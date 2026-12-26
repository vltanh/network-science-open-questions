module

public import OddDiameter.Direct

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y z v u w t : V} {n : ℕ}

lemma leaf_out (hv : v ∈ leaves (support G) (direct G)) (hb : Branch G v) :
    ∃ u ∈ G v, ¬ Branch (rev G) u := by
  obtain ⟨x, hx, y, hy, he⟩ := one_lt_card.mp hb
  by_contra! hs
  have hm : ∀ z ∈ G v, (v,z) ∈ incident (direct G) v :=
    fun z hz => mem_incident.mpr ⟨mem_direct.mpr ⟨hz, hb, hs z hz⟩, .inl rfl⟩
  have ht := card_le_one.mp (mem_leaves.mp hv).2 _ (hm x hx) _ (hm y hy)
  exact he (congrArg Prod.snd ht)

lemma leaf_in (hv : v ∈ leaves (support G) (direct G)) (hb : Branch (rev G) v) :
    ∃ u ∈ rev G v, ¬ Branch G u := by
  obtain ⟨x, hx, y, hy, he⟩ := one_lt_card.mp hb
  by_contra! hs
  have hm : ∀ z ∈ rev G v, (z,v) ∈ incident (direct G) v :=
    fun z hz => mem_incident.mpr ⟨mem_direct.mpr ⟨mem_rev.mp hz, hs z hz, hb⟩, .inr rfl⟩
  have ht := card_le_one.mp (mem_leaves.mp hv).2 _ (hm x hx) _ (hm y hy)
  exact he (congrArg Prod.fst ht)

lemma leaf_high (h : Within G n) (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2)
    (hv : v ∈ leaves (support G) (direct G)) : Branch G v ∧ Branch (rev G) v := by
  rcases mem_support.mp (mem_leaves.mp hv).1 with hb|hb
  · obtain ⟨u, hu, he⟩ := leaf_out hv hb
    exact ⟨hb, before_small h hr hu he⟩
  · obtain ⟨u, hu, he⟩ := leaf_in hv hb
    exact ⟨after_small h hs (mem_rev.mp hu) he, hb⟩

lemma forced (h : Budget G 5) (hb : Branch (rev G) x)
    (hu : u ∈ rev G x) (hn : ¬ Branch G u)
    (hv : v ∈ G t) (hm : ¬ Branch (rev G) v) (hne : u ≠ v) :
    ∃ s ≤ 3, Walk G x t s := by
  obtain ⟨w, hw⟩ := h.singleton hn
  obtain ⟨z, hz⟩ := h.reverse.singleton hm
  have hu' := mem_rev.mp hu
  have hv' := mem_rev.mpr hv
  rw [hw, mem_singleton] at hu'
  rw [hz, mem_singleton] at hv'
  obtain ⟨s, ht, hwlk⟩ := h.close u v
  cases s with
  | zero => exact False.elim (hne hwlk.zero)
  | succ s =>
    obtain ⟨a, ha, hp⟩ := hwlk.first
    rw [hw, mem_singleton, ← hu'] at ha
    subst a
    cases s with
    | zero => exact False.elim (hm (hp.zero ▸ hb))
    | succ s =>
      obtain ⟨a, ha, hp⟩ := hp.last
      have he := mem_rev.mpr ha
      rw [hz, mem_singleton, ← hv'] at he
      subst a
      exact ⟨s, by omega, hp⟩

lemma exceptional (h : Budget G 5) (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2)
    (hl : ∀ a, a ∉ G a) (hx : x ∈ leaves (support G) (direct G)) :
    ∃ z, ∀ t ∈ leaves (support G) (direct G),
      (∃ s ≤ 3, Walk G x t s) ∨ (t = z ∧ ∀ y ∈ G x, ¬ Branch (rev G) y) := by
  have hh := leaf_high h.enlarge hs hr hx
  obtain ⟨u, hu, hn⟩ := leaf_in hx hh.2
  obtain ⟨z, hz⟩ : ∃ z, ¬ Branch (rev G) u → rev G u = {z} := by
    by_cases hb : Branch (rev G) u
    · exact ⟨x, fun e => False.elim (e hb)⟩
    · obtain ⟨z, hz⟩ := h.reverse.singleton hb
      exact ⟨z, fun _ => hz⟩
  refine ⟨z, ?_⟩
  intro t ht
  obtain ⟨v, hv, hm⟩ := leaf_out ht (leaf_high h.enlarge hs hr ht).1
  by_cases he : u = v
  · subst v
    by_cases hf : ∃ s ≤ 3, Walk G x t s
    · exact .inl hf
    have hu' := mem_rev.mpr hv
    rw [hz hm, mem_singleton] at hu'
    refine .inr ⟨hu', ?_⟩
    intro y hy hby
    obtain ⟨r, hr, s, hs, hrs⟩ := one_lt_card.mp hh.2
    obtain ⟨w, hw, hwu⟩ : ∃ w ∈ rev G x, w ≠ u := by
      by_cases he : r = u
      · exact ⟨s, hs, by rw [← he]; exact hrs.symm⟩
      · exact ⟨r, hr, he⟩
    have hnw : ¬ Branch G w := by
      intro hbw
      have h₁ : (w,x) ∈ incident (direct G) x :=
        mem_incident.mpr ⟨mem_direct.mpr ⟨mem_rev.mp hw, hbw, hh.2⟩, .inr rfl⟩
      have h₂ : (x,y) ∈ incident (direct G) x :=
        mem_incident.mpr ⟨mem_direct.mpr ⟨hy, hh.1, hby⟩, .inl rfl⟩
      have he : x = y := congrArg Prod.snd (card_le_one.mp (mem_leaves.mp hx).2 _ h₁ _ h₂)
      exact hl _ (he ▸ hy)
    exact hf (forced h hh.2 hw hnw hv hm hwu)
  · exact .inl (forced h hh.2 hu hn hv hm he)

lemma unique_exit (hx : x ∈ leaves (support G) (direct G)) (hb : Branch G x)
    (hy : y ∈ G x) (hby : Branch (rev G) y)
    (hz : z ∈ G x) (hbz : Branch (rev G) z) : y = z := by
  have hm : (x,y) ∈ incident (direct G) x :=
    mem_incident.mpr ⟨mem_direct.mpr ⟨hy, hb, hby⟩, .inl rfl⟩
  have hn : (x,z) ∈ incident (direct G) x :=
    mem_incident.mpr ⟨mem_direct.mpr ⟨hz, hb, hbz⟩, .inl rfl⟩
  exact congrArg Prod.snd (card_le_one.mp (mem_leaves.mp hx).2 _ hm _ hn)

lemma clean_exit (ht : t ∈ clean G) (hb : Branch (rev G) t) (hw : Branch (rev G) w)
    (he : t ∈ G w) : Branch G w := by
  by_contra hn
  exact (mem_sdiff.mp ht).2 (mem_image.mpr
    ⟨(w,t), mem_dirty.mpr ⟨he, hn, hw, hb⟩, rfl⟩)

noncomputable def relay (G : V → Finset V) (g : V → V) (v : V) :=
  if hv : ∃ w, G v = {w} then g (Classical.choose hv) else g v

lemma relay_branch {g : V → V} (hb : Branch G v) : relay G g v = g v := by
  have hn : ¬ ∃ w, G v = {w} := by
    rintro ⟨w, hw⟩
    unfold Branch at hb
    rw [hw, card_singleton] at hb
    omega
  simp [relay, hn]

lemma relay_small {g : V → V} (h : Within G n) (hb : ¬ Branch G v)
    (he : w ∈ G v) : relay G g v = g w := by
  have hs := h.singleton hb
  have hm := Classical.choose_spec hs
  rw [hm, mem_singleton] at he
  simp only [relay, dite_eq_left hs, he]

end OddDiameter
