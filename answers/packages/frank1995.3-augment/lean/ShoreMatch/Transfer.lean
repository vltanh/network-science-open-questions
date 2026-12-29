module

public import ShoreMatch.Decode

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShoreMatch

variable {V I C E A : Type}

/-- Transfer endpoint capacities to a pseudocover no larger than any cover. See `thm:transfer`. -/
theorem transfer (V I C E : Type) [Fintype I] [Fintype E]
    (c : I → C) (r : I → Prop) (P : I → V → Prop) (hp : Pieces c r P)
    (R : Ends I → Ends I → Prop) (ho : Ordered R) (hc : Compatible c r P R)
    (x : Ends E → V) (hx : Connected c P x) :
    ∃ T h y a, Routed c r P T h y a ∧
      (∀ v, Load T y v ≤ Load univ x v) ∧
      ∀ (D : Type) [Fintype D] (z : Ends D → V), Connected c P z → #T ≤ 2 * Fintype.card D := by
  obtain ⟨a,ha⟩ := allocate V I C E c r P hp x hx
  obtain ⟨g,hg,inj⟩ := encode V I C E c r P R ho hc x a ha
  obtain ⟨f,hf,sub,best⟩ := improve _ _ g hg
  obtain ⟨h,b,hb⟩ := decode V I C c r P hp R ho hc f hf (x ∘ a) (fun u _ => ha.2.1 u)
  refine ⟨Exposed f,h,x ∘ a,b,hb,?_,?_⟩
  · intro v
    apply card_le_card_of_injOn a
    · exact fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    intro s hs t ht
    exact inj (sub (mem_filter.mp hs).1) (sub (mem_filter.mp ht).1)
  intro D inst z hz
  obtain ⟨a',ha'⟩ := allocate V I C D c r P hp z hz
  obtain ⟨g',hg',inj'⟩ := encode V I C D c r P R ho hc z a' ha'
  have le : #(Exposed g') ≤ #(univ : Finset (Ends D)) :=
    card_le_card_of_injOn a' (fun _ _ => mem_univ _) inj'
  apply (best _ hg').trans
  simpa [Ends, Fintype.card_prod, Nat.mul_comm] using le

end ShoreMatch
