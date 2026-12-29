module

public import PathCover.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

private def fromTail : V ⊕ Box V → Box V → Prop
  | .inl x, p => x ∈ p.1
  | .inr q, p => Before q p

private def toHead : Box V → V ⊕ Box V → Prop
  | p, .inl y => y ∈ p.2
  | p, .inr q => Before p q

private def Supported (S : Finset (Box V)) (g : Equiv.Perm (V ⊕ Box V)) :=
  (∀ x, g x = x ∨ Link x (g x)) ∧
  ∀ q ∈ S, ∃ x, Link x (g x) ∧ fromTail x q ∧ toHead q (g x)

private lemma chainBefore {p q r : Box V} (h : Before p q) (k : Before q r) :
    Before p r :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

private lemma extendTail {p q : Box V} {x : V ⊕ Box V}
    (h : Link x (.inr p)) (k : Before p q) : fromTail x q := by
  cases x with
  | inl a => exact k.1 h
  | inr a => exact chainBefore h.2 k

private lemma extendHead {p q : Box V} {y : V ⊕ Box V}
    (h : Before q p) (k : Link (.inr p) y) : toHead q y := by
  cases y with
  | inl b => exact h.2 k
  | inr b => exact chainBefore h k.2

private lemma across {p : Box V} {x y : V ⊕ Box V}
    (h : Link x (.inr p)) (k : Link (.inr p) y) : Link x y := by
  cases x <;> cases y
  · trivial
  · exact k.2.1 h
  · exact h.2.2 k
  · refine ⟨?_, chainBefore h.2 k.2⟩
    intro he
    subst he
    exact h.1 (Prod.ext (Subset.antisymm h.2.1 k.2.1) (Subset.antisymm k.2.2 h.2.2))

private lemma routeSupported {S : Finset (Box V)} {g : Equiv.Perm (V ⊕ Box V)}
    (hg : Route S g) : Supported S g := by
  constructor
  · intro x
    have h := hg x
    split at h
    · exact Or.inr h.2
    exact Or.inl h
  intro q hq
  have h := hg (.inr q)
  rw [ite_eq_left (show Live S (.inr q) from hq)] at h
  refine ⟨.inr q, h.2, ⟨Subset.refl _, Subset.refl _⟩, ?_⟩
  exact extendHead (p := q) ⟨Subset.refl _, Subset.refl _⟩ h.2

private def pinned [Fintype V] (g : Equiv.Perm (V ⊕ Box V)) :=
  univ.filter fun x => g x = x

private lemma suppress [Fintype V] {S : Finset (Box V)} {g : Equiv.Perm (V ⊕ Box V)}
    (hg : Supported S g) (p : Box V) (hp : g (.inr p) ≠ .inr p) :
    ∃ h, Supported S h ∧ #(pinned g) < #(pinned h) := by
  let a := g.symm (.inr p)
  have ha : g a = .inr p := g.apply_symm_apply _
  have hap : a ≠ .inr p := by
    intro he
    exact hp (he ▸ ha)
  have h₁ : Link a (.inr p) := by
    have h := hg.1 a
    rw [ha] at h
    exact h.resolve_left (Ne.symm hap)
  have h₂ := (hg.1 (.inr p)).resolve_left hp
  have h₃ := across h₁ h₂
  let h := (Equiv.swap (.inr p) a).trans g
  have fix : h (.inr p) = .inr p := by
    simp only [h, Equiv.trans_apply, Equiv.swap_apply_left, ha]
  have join : h a = g (.inr p) := by
    simp only [h, Equiv.trans_apply, Equiv.swap_apply_right]
  have same (x) (hx : x ≠ .inr p) (hxa : x ≠ a) : h x = g x := by
    simp only [h, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx hxa]
  refine ⟨h, ⟨?_, ?_⟩, card_lt_card ?_⟩
  · intro x
    by_cases he : x = .inr p
    · exact Or.inl (he.symm ▸ fix)
    by_cases he' : x = a
    · rw [he', join]
      exact Or.inr h₃
    rw [same x he he']
    exact hg.1 x
  · intro q hq
    obtain ⟨x, hx, hl, hr⟩ := hg.2 q hq
    by_cases he : x = .inr p
    · subst x
      refine ⟨a, ?_⟩
      rw [join]
      exact ⟨h₃, extendTail h₁ hl, hr⟩
    by_cases he' : x = a
    · subst x
      rw [ha] at hr
      refine ⟨a, ?_⟩
      rw [join]
      exact ⟨h₃, hl, extendHead hr h₂⟩
    refine ⟨x, ?_⟩
    rw [same x he he']
    exact ⟨hx, hl, hr⟩
  · have sub : pinned g ⊆ pinned h := by
      intro x hx
      have he := (mem_filter.mp hx).2
      have hxp : x ≠ .inr p := by
        intro eq
        subst x
        exact hp he
      have hxa : x ≠ a := by
        intro eq
        subst x
        exact hap (he.symm.trans ha)
      exact mem_filter.mpr ⟨mem_univ _, (same x hxp hxa).trans he⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨.inr p, mem_filter.mpr ⟨mem_univ _, fix⟩, fun H => hp (mem_filter.mp H).2⟩

/-- Suppressing rectangle nodes yields a covering permutation. See `lem:splice`. -/
theorem splice (V : Type) [Fintype V] (S : Finset (Box V))
    (f : Equiv.Perm (V ⊕ Box V)) (hf : Route S f) : ∃ g, Covers g S := by
  let R := univ.filter (Supported S)
  have hfR : f ∈ R := mem_filter.mpr ⟨mem_univ _, routeSupported hf⟩
  obtain ⟨g, hg, hmax⟩ := exists_max_image R (fun h => #(pinned h)) ⟨f, hfR⟩
  have hs := (mem_filter.mp hg).2
  have fixed (p : Box V) : g (.inr p) = .inr p := by
    by_contra hp
    obtain ⟨h, hh, hlt⟩ := suppress hs p hp
    exact (not_lt_of_ge (hmax h (mem_filter.mpr ⟨mem_univ _, hh⟩))) hlt
  have toVertex (x : V) : ∃ y, g (.inl x) = .inl y := by
    cases he : g (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr p => cases g.injective (he.trans (fixed p).symm)
  let v := fun x => Classical.choose (toVertex x)
  have hv (x : V) : g (.inl x) = .inl (v x) := Classical.choose_spec (toVertex x)
  have hinj : Function.Injective v := by
    intro x y he
    have hgxy : g (.inl x) = g (.inl y) := by rw [hv, hv, he]
    exact Sum.inl.inj (g.injective hgxy)
  refine ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro q hq
  obtain ⟨x, hx, hl, hr⟩ := hs.2 q hq
  cases x with
  | inl x =>
    rw [hv] at hr
    exact ⟨x, hl, hr⟩
  | inr p =>
    rw [fixed] at hx
    exact (hx.1 rfl).elim

end PathCover
