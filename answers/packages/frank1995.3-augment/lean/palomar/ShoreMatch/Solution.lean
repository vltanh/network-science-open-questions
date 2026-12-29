module

public import ShoreMatch.Transfer

public section
open Finset
open ShoreMatch
open scoped Classical

namespace ShoreMatchChallenge

theorem allocate (V I C E : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (hp : Pieces c r P) (x : Ends E → V)
    (hx : Connected c P x) : ∃ a, Allocated c r P x a := by
  exact ShoreMatch.allocate V I C E c r P hp x hx

theorem encode (V I C E : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (R : Ends I → Ends I → Prop)
    (ho : Ordered R) (hc : Compatible c r P R)
    (x : Ends E → V) (a : Ends I → Ends E) (ha : Allocated c r P x a) :
    ∃ f, Matching (Link R) f ∧ Set.InjOn a (Exposed f) := by
  exact ShoreMatch.encode V I C E c r P R ho hc x a ha

theorem improve (A : Type) [Fintype A] (L : A → A → Prop)
    (g : A → A) (hg : Matching L g) :
    ∃ f, Matching L f ∧ Exposed f ⊆ Exposed g ∧
      ∀ h, Matching L h → #(Exposed f) ≤ #(Exposed h) := by
  exact ShoreMatch.improve A L g hg

theorem decode (V I C : Type) [Fintype I] (c : I → C) (r : I → Prop)
    (P : I → V → Prop) (hp : Pieces c r P) (R : Ends I → Ends I → Prop)
    (ho : Ordered R) (hc : Compatible c r P R)
    (f : Ends I → Ends I) (hf : Matching (Link R) f) (y : Ends I → V)
    (hy : ∀ u ∈ Exposed f, Shore c P u (y u)) :
    ∃ h a, Routed c r P (Exposed f) h y a := by
  exact ShoreMatch.decode V I C c r P hp R ho hc f hf y hy

theorem transfer (V I C E : Type) [Fintype I] [Fintype E]
    (c : I → C) (r : I → Prop) (P : I → V → Prop) (hp : Pieces c r P)
    (R : Ends I → Ends I → Prop) (ho : Ordered R) (hc : Compatible c r P R)
    (x : Ends E → V) (hx : Connected c P x) :
    ∃ T h y a, Routed c r P T h y a ∧
      (∀ v, Load T y v ≤ Load univ x v) ∧
      ∀ (D : Type) [Fintype D] (z : Ends D → V), Connected c P z → #T ≤ 2 * Fintype.card D := by
  exact ShoreMatch.transfer V I C E c r P hp R ho hc x hx

end ShoreMatchChallenge
