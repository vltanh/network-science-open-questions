module

public import PositiveDiameter.Expansion

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V W U : Type*} {G : V → V → Prop} {H : W → W → Prop} {K : U → U → Prop}
  {π : V → W} {σ : V → U} {d : ℕ}

lemma projection_closed (hp : Projection G H π) (a b : V) :
    (a = b ∨ G a b) ↔ (π a = π b ∨ H (π a) (π b)) := by
  rw [hp.2.1]
  by_cases he : a = b <;> simp [he]

lemma twins_closed {x x' y y' : V} (hx : Twins G x x') (hy : Twins G y y') :
    (x = y ∨ G x y) ↔ (x' = y' ∨ G x' y') := by
  rw [hx.1]
  simpa only [eq_comm (a := y), eq_comm (a := y')] using hy.2 x'

variable [Fintype W]

private lemma representatives (H : W → W → Prop) :
    ∃ r : W → W, (∀ w, Twins H (r w) w) ∧ ∀ a b, Twins H a b → r a = r b := by
  let select (s : Finset W) (h : s.Nonempty) := Classical.choose h
  have hb : ∀ w, (block H w).Nonempty := fun w => ⟨w, mem_block.mpr (Twins.refl H w)⟩
  refine ⟨fun w => select _ (hb w), fun w => ?_, ?_⟩
  · exact (mem_block.mp (Classical.choose_spec (hb w))).symm
  · intro a b h
    exact congrArg (fun s : {s : Finset W // s.Nonempty} => select _ s.property)
      (show (⟨block H a, hb a⟩ : {s : Finset W // s.Nonempty}) =
        ⟨block H b, hb b⟩ from Subtype.ext h.block_eq)

variable [Fintype U]

private lemma twin_bijection (f : W → U)
    (h : ∀ a b, Twins H a b ↔ Twins K (f a) (f b))
    (hc : ∀ a, (block H a).card = (block K (f a)).card)
    (hs : ∀ y, ∃ a, Twins K (f a) y) :
    ∃ g : W → U, Function.Bijective g ∧ ∀ a, Twins K (f a) (g a) := by
  obtain ⟨r, hr, he⟩ := representatives H
  let map : ∀ a, ↥(block H a) ≃ ↥(block K (f a)) := fun a =>
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hc])
  let g : W → U := fun a => (map (r a) ⟨a, mem_block.mpr (hr a)⟩).val
  have hg : ∀ a, Twins K (f a) (g a) := fun a =>
    ((h _ _).mp (hr a)).symm.trans
      (mem_block.mp (map (r a) ⟨a, mem_block.mpr (hr a)⟩).property)
  have how : ∀ a b, r a = b → ∀ hm : a ∈ block H b, g a = (map b ⟨a, hm⟩).val := by
    rintro a _ rfl _
    rfl
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · intro a b ht
    have h₁ := hg a
    rw [ht] at h₁
    have hab := (h _ _).mpr (h₁.trans (hg b).symm)
    have hb : b ∈ block H (r a) := mem_block.mpr ((hr a).trans hab)
    rw [how b _ (he _ _ hab).symm hb] at ht
    exact congrArg Subtype.val ((map (r a)).injective
      (show (map (r a) ⟨a, mem_block.mpr (hr a)⟩) = map (r a) ⟨b, hb⟩ from Subtype.ext ht))
  · intro y
    obtain ⟨a, ha⟩ := hs y
    have hy : y ∈ block K (f (r a)) := mem_block.mpr (((h _ _).mp (hr a)).trans ha)
    obtain ⟨⟨b, hb⟩, hby⟩ := (map (r a)).surjective ⟨y, hy⟩
    have hba := (mem_block.mp hb).symm.trans (hr a)
    exact ⟨b, (how b _ (he _ _ hba) hb).trans (congrArg Subtype.val hby)⟩

theorem unique_core (hl : Loopless H) (hk : Loopless K)
    (hp : Projection G H π) (hs : Projection G K σ)
    (hc : ∀ v, (block H (π v)).card = (block K (σ v)).card) :
    ∃ e : W ≃ U, ∀ a b, H a b ↔ K (e a) (e b) := by
  obtain ⟨s, hs'⟩ := Function.surjective_iff_hasRightInverse.mp hp.1
  let f := σ ∘ s
  have hf : ∀ a b, Twins H a b ↔ Twins K (f a) (f b) := by
    intro a b
    have ht := (twin_projection (x := s a) (y := s b) hp).symm.trans (twin_projection hs)
    rw [hs' _, hs' _] at ht
    exact ht
  have hcard : ∀ a, (block H a).card = (block K (f a)).card := by
    intro a
    have ht := hc (s a)
    rw [hs' _] at ht
    exact ht
  have hv : ∀ y, ∃ a, Twins K (f a) y := by
    intro y
    obtain ⟨v, rfl⟩ := hs.1 y
    refine ⟨π v, (twin_projection hs).mp ((twin_projection hp).mpr ?_)⟩
    rw [hs' _]
    exact Twins.refl _ _
  obtain ⟨g, hg, ht⟩ := twin_bijection f hf hcard hv
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  intro a b
  change H a b ↔ K (g a) (g b)
  have h₁ := (projection_closed hp (s a) (s b)).symm.trans
    ((projection_closed hs _ _).trans (twins_closed (ht a) (ht b)))
  rw [hs' _, hs' _] at h₁
  by_cases he : a = b
  · simp [he, hl b, hk (g b)]
  · simpa only [he, hg.1.ne he, false_or] using h₁

end PositiveDiameter
