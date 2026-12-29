module

public import PathCover.Paths

public section
open Finset
open PathCover
open scoped Classical

namespace PathCoverChallenge

theorem projections (V : Type) [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (hm : 2 ≤ m) (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p)
    (hi : ∀ p ∈ S, ∀ q ∈ S, Touch p q → p = q) :
    #S ≤ #(S.biUnion Prod.fst) ∧ #S ≤ #(S.biUnion Prod.snd) := by
  exact PathCover.projections V G m S hm hb ht hi

theorem matching (V : Type) [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (hm : 2 ≤ m) (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p)
    (hn : Nested S) : ∃ f, Route S f := by
  exact PathCover.matching V G m S hm hb ht hn

theorem splice (V : Type) [Fintype V] (S : Finset (Box V))
    (f : Equiv.Perm (V ⊕ Box V)) (hf : Route S f) : ∃ g, Covers g S := by
  exact PathCover.splice V S f hf

theorem switching (V : Type) [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p) (hc : Closed S) (k : Box V)
    (hk : k ∈ S) (f : Equiv.Perm V) (hf : ∀ p ∈ S, Compat p k → Hit f p) :
    ∃ g, Covers g S := by
  exact PathCover.switching V G m S hb ht hc k hk f hf

theorem permutation (V : Type) [Fintype V] (G : Arc V) (m : ℕ)
    (hm : 2 ≤ m) (hb : Bound G m) : ∃ f, ∀ p, Tight G m p → Hit f p := by
  exact PathCover.permutation V G m hm hb

theorem prune (V : Type) [Fintype V] (G H : Arc V) (m : ℕ)
    (hs : (∀ ⦃x y⦄, G x y → G y x)) (hb : Bound G m) (hh : (∀ ⦃x y⦄, H x y → H y x))
    (hn : Fresh G H) (hc : Spans G H m)
    (hd : ∀ x y z w, H x y → H x z → H x w → y = z ∨ y = w ∨ z = w) :
    ∃ F : Arc V, (∀ x y, F x y → H x y) ∧ (∀ ⦃x y⦄, F x y → F y x) ∧ Spans G F m ∧ Linear F ∧ Short F m := by
  exact PathCover.prune V G H m hs hb hh hn hc hd

theorem paths (V : Type) [Fintype V] (G : Arc V) (k : ℕ)
    (hs : (∀ ⦃x y⦄, G x y → G y x)) (hn : k + 2 ≤ Fintype.card V)
    (hg : ∀ p, Gap G p → spanOf p + k ≤ Fintype.card V) :
    ∃ H : Arc V, (∀ ⦃x y⦄, H x y → H y x) ∧ Fresh G H ∧ Linear H ∧ Raises G H k ∧
      Short H (Fintype.card V - k) := by
  exact PathCover.paths V G k hs hn hg

end PathCoverChallenge
