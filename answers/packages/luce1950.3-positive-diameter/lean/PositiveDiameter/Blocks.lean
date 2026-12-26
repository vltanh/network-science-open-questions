module

public import PositiveDiameter.Twins

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ} {P : Profile V n} {x y : V}

lemma mem_holes {p : V × V} :
    p ∈ P.holes G ↔ P.permits p.1 p.2 ∧ ¬ G p.1 p.2 := by simp [Profile.holes]

lemma incident (h : ¬ P.Clean G x) :
    ∃ p ∈ P.holes G, p.1 = x ∨ p.2 = x := by
  by_contra he
  push Not at he
  apply h
  constructor
  · intro y hy
    by_contra ha
    exact (he (x, y) (mem_holes.mpr ⟨hy, ha⟩)).1 rfl
  · intro y hy
    by_contra ha
    exact (he (y, x) (mem_holes.mpr ⟨hy, ha⟩)).2 rfl

lemma dirty_count (P : Profile V n) (G : V → V → Prop) :
    (univ.filter fun x => ¬ P.Clean G x).card ≤ 2 * (P.holes G).card := by
  let T := P.holes G
  have hs : (univ.filter fun x => ¬ P.Clean G x) ⊆ T.image Prod.fst ∪ T.image Prod.snd := by
    intro y hy
    obtain ⟨p, hp, he|he⟩ := incident (mem_filter.mp hy).2
    · exact mem_union_left _ (mem_image.mpr ⟨p, hp, he⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p, hp, he⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [two_mul]
  exact hh.trans (Nat.add_le_add card_image_le card_image_le)

theorem block_incidence (P : Profile V n) (G : V → V → Prop) (x : V) :
    ((block G x).filter fun y => ¬ P.Clean G y).card ≤ (P.holes G).card := by
  let f := fun v => if h : ¬ P.Clean G v then Classical.choose (incident h) else (v, v)
  have hp : ∀ v, ¬ P.Clean G v → f v ∈ P.holes G ∧ ((f v).1 = v ∨ (f v).2 = v) := by
    intro v h
    unfold f
    rw [dite_eq_left h]
    exact Classical.choose_spec (incident h)
  apply card_le_card_of_injOn f
  · exact fun v hv => (hp v (mem_filter.mp hv).2).1
  · intro u hu v hv he
    obtain ⟨hu₁, hu₂⟩ := mem_filter.mp hu
    obtain ⟨hv₁, hv₂⟩ := mem_filter.mp hv
    have ht := (mem_block.mp hu₁).symm.trans (mem_block.mp hv₁)
    obtain ⟨hf, hh⟩ := hp u hu₂
    have hm := (hp v hv₂).2
    rw [← he] at hm
    have ha := (mem_holes.mp hf).2
    by_contra hne
    rcases hh with h₁|h₁ <;> rcases hm with h₂|h₂
    · exact hne (h₁.symm.trans h₂)
    · rw [h₁, h₂] at ha
      exact ha (ht.adj hne)
    · rw [h₁, h₂] at ha
      exact ha (ht.symm.adj (Ne.symm hne))
    · exact hne (h₁.symm.trans h₂)

omit [Fintype V] in
private lemma not_both_endpoints (hn : 2 ≤ n) (hf : P.Fits G) (h : Twins G x y)
    (hx : ¬ (0 < P.level x ∧ P.level x < n))
    (hy : ¬ (0 < P.level y ∧ P.level y < n)) : x = y := by
  have hbad : ∀ u, ¬ (0 < P.level u ∧ P.level u < n) → u = P.root ∨ u = P.terminal := by
    intro u hu
    by_cases he : u = P.root
    · exact .inl he
    · exact .inr (by by_contra hne; exact hu (P.interior _ he hne))
  have ha : ¬ G P.root P.terminal := by
    intro he
    have hh := (hf _ _ he).2
    rw [P.terminal_target, P.initial] at hh
    omega
  by_contra hne
  rcases hbad x hx with e|e <;> rcases hbad y hy with f|f
  · exact hne (e.trans f.symm)
  · exact ha (e ▸ f ▸ h.adj hne)
  · exact ha (e ▸ f ▸ h.symm.adj (Ne.symm hne))
  · exact hne (e.trans f.symm)

theorem large_block (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card) :
    (0 < P.level x ∧ P.level x < n) ∧ P.Clean G x ∧
      ∀ y, y ∈ block G x ↔ P.level y = P.level x ∧ P.Clean G y := by
  have he : ∃ v ∈ block G x, (0 < P.level v ∧ P.level v < n) ∧ P.Clean G v := by
    by_contra hh
    have ht : ∀ v ∈ block G x, P.Clean G v → ¬ (0 < P.level v ∧ P.level v < n) :=
      fun v hv hc hi => hh ⟨v, hv, hi, hc⟩
    have h₁ := block_incidence P G x
    have h₂ := (block G x).card_filter_add_card_filter_not (P.Clean G)
    have h₃ : ((block G x).filter (P.Clean G)).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨hu', huc⟩ := mem_filter.mp hu
      obtain ⟨hv', hvc⟩ := mem_filter.mp hv
      exact not_both_endpoints (by omega) hf ((mem_block.mp hu').symm.trans
        (mem_block.mp hv')) (ht u hu' huc) (ht v hv' hvc)
    omega
  obtain ⟨v, hv, hi, hc⟩ := he
  obtain ⟨hl, hclean⟩ := (clean_class hn hf hi hc).mp (mem_block.mp hv).symm
  have hu : 0 < P.level x ∧ P.level x < n := hl.symm ▸ hi
  exact ⟨hu, hclean, fun _ => mem_block.trans (clean_class hn hf hu hclean)⟩

end PositiveDiameter
