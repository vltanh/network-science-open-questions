module

public import DiameterThree.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

private lemma chooseOne (H : SimpleGraph V) (p : V) :
    ∃ x, p ∈ ports H → H.degree x ≤ 1 ∧ (H.degree x = 0 → x = p) ∧
        ∀ v, H.Adj v x → v = p := by
  by_cases h : p ∈ ports H
  · rcases (mem_filter.mp h).2 with z | ⟨x, a, b⟩
    · refine ⟨p, fun _ => ⟨by omega, fun _ => rfl, ?_⟩⟩
      intro v hv
      have := (H.degree_pos_iff_exists_adj p).mpr ⟨v, hv.symm⟩
      omega
    · refine ⟨x, fun _ => ⟨b.le, fun h0 => by omega, ?_⟩⟩
      intro v hv
      exact (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp b).unique hv.symm a.symm
  · exact ⟨p, fun hp => (h hp).elim⟩

/-- A thin set with one representative for each isolate or support of a leaf. See `lem:select`. -/
theorem select (V : Type) [Fintype V] (H : SimpleGraph V) :
    ∃ X, Thin H X ∧ X.card = (ports H).card := by
  choose f hf using chooseOne H
  have inj : Set.InjOn f ↑(ports H) := by
    intro p hp q hq e
    have a := hf p hp
    have b := hf q hq
    rw [← e] at b
    by_cases z : H.degree (f p) = 0
    · exact (a.2.1 z).symm.trans (b.2.1 z)
    · obtain ⟨v, hv⟩ := (H.degree_pos_iff_exists_adj _).mp (Nat.pos_of_ne_zero z)
      exact (a.2.2 v hv.symm).symm.trans (b.2.2 v hv.symm)
  refine ⟨(ports H).image f, ⟨?_, ?_⟩, card_image_of_injOn inj⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (hf p hp).1
  · intro v
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax, bx⟩ := mem_filter.mp hx
    obtain ⟨ay, by'⟩ := mem_filter.mp hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ax
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ay
    exact congrArg f (((hf p hp).2.2 v bx).symm.trans ((hf q hq).2.2 v by'))

end DiameterThree
