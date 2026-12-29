module

public import DirectedClan.Order

public section
open Finset
open DirectedClan
open scoped Classical

namespace DirectedClanChallenge

theorem ordinary {V : Type} {G : V → V → Prop} {S : Set V} {n : ℕ}
    (hn : 0 < n) (hs : S.Nonempty) :
    (Clan G S n n ↔ Clique G S n ∧ Inside G S n) ∧
    (Clan G S n n ↔ Clique G S n ∧ Club G S n) := by
  exact DirectedClan.ordinary hn hs

theorem minimum {V : Type} {G : V → V → Prop} {S : Set V} {m n a D : ℕ}
    (h : Profile G S m n a D) :
    ∃ f : Core D → V, Function.Injective f ∧ ∀ i, f i ∈ S := by
  exact DirectedClan.minimum h

theorem ceiling {V : Type} {G : V → V → Prop} {S : Set V} {m n a D : ℕ}
    (h : Profile G S m n a D) : Admissible m n a D := by
  exact DirectedClan.ceiling h

theorem distances {D a : ℕ} (ha : a = D ∨ 2 ≤ a)
    (x y : Core D) (t : ℕ) :
    (Near (@Arc D a) (Base D a) (.inl x) (.inl y) t ↔ cyclic x y ≤ t) ∧
    (Near (@Arc D a) Set.univ (.inl x) (.inl y) t ↔ min a (cyclic x y) ≤ t) := by
  exact DirectedClan.distances ha x y t

theorem outside {D a : ℕ} (p : Port D a) (i : Fin (a-1)) :
    ∃ x y : Core D, ∀ t,
      (Near Arc Set.univ (.inl x) (.inr (p,i)) t → a + (i.val+1) ≤ t) ∧
      (Near Arc Set.univ (.inr (p,i)) (.inl y) t → a + (a-1-i.val) ≤ t) := by
  exact DirectedClan.outside p i

theorem terminals {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (p : Port D a) (hp : Used U p) :
    (∃ i : Fin (a-1), i.val = 0 ∧ Sum.inr (p,i) ∈ U) ∧
      ∃ j : Fin (a-1), j.val+2 = a ∧ Sum.inr (p,j) ∈ U := by
  exact DirectedClan.terminals hs hi p hp

theorem cluster {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (ht : m+3 ≤ 3*a) (hd : m+2 ≤ D+a)
    (p : Port D a) (hp : Used U p) :
    ∀ q, Used U q → cyclic q.val.2 p.val.1 + a ≤ D := by
  exact DirectedClan.cluster hs hi ht hd p hp

theorem barrier {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (ht : m+3 ≤ 3*a) (hd : m+2 ≤ D+a) :
    U ⊆ Base D a := by
  exact DirectedClan.barrier hs hi ht hd

theorem realization {m n a D : ℕ} (h : Admissible m n a D) :
    Profile Arc (Base D a) m n a D := by
  exact DirectedClan.realization h

theorem classification (m n a D : ℕ) :
    Possible m n a D ↔ Admissible m n a D := by
  exact DirectedClan.classification m n a D

theorem equalBound {n a D : ℕ} (h : Possible n n a D) :
    D - a ≤ (n-1)/3 := by
  exact DirectedClan.equalBound h

theorem equalSharp {n : ℕ} (hn : 0 < n) :
    Possible n n (n - (n-1)/3) n := by
  exact DirectedClan.equalSharp hn

end DirectedClanChallenge
