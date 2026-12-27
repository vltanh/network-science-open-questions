module

public import HakimiBonds.Exclusion
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



def absent (A : Adj) (V : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (V.erase x).filter (fun y => A x y = 0)

def marked (A : Adj) (V : Finset ℕ) (j x : ℕ) : Finset (Finset ℕ) :=
  ((absent A V x).powersetCard j).image (insert x)

def excluded (A : Adj) (V : Finset ℕ) (j : ℕ) : Finset (Finset ℕ) :=
  V.biUnion (marked A V j)

variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

variable {i j : ℕ}

theorem marked_order (ha : Undirected A) (hx : x ∈ V) (hs : S ∈ marked A V j x) :
    S ⊆ V ∧ S.card = j+1 ∧ IsolatedIn A S x := by
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨hT,hn⟩ := mem_powersetCard.mp ht
  have hm : ∀ y ∈ T, y ≠ x ∧ y ∈ V ∧ A x y = 0 := by
    intro y hy
    have he := hT hy
    simp [absent,and_assoc] at he
    exact he
  have hne : x ∉ T := fun hh => (hm _ hh).1 rfl
  refine ⟨insert_subset hx (fun {y} hy => (hm y hy).2.1),?_,mem_insert_self ..,?_⟩
  · rw [card_insert_of_notMem hne,hn]
  intro y hy
  rcases mem_insert.mp hy with rfl|ht'
  · exact ha.diag _
  exact (hm y ht').2.2

theorem excluded_order (ha : Undirected A) (hs : S ∈ excluded A V j) :
    S ⊆ V ∧ S.card = j+1 ∧ ∃ x, IsolatedIn A S x := by
  obtain ⟨x,hx,ht⟩ := mem_biUnion.mp hs
  obtain ⟨hu,hn,hi⟩ := marked_order ha hx ht
  exact ⟨hu,hn,x,hi⟩

theorem card_marked (A : Adj) (V : Finset ℕ) (j x : ℕ) :
    (marked A V j x).card = (absent A V x).card.choose j := by
  rw [← card_powersetCard]
  apply card_image_of_injOn
  intro S hs T ht he
  have hS := (mem_powersetCard.mp hs).1
  have hT := (mem_powersetCard.mp ht).1
  have hn : x ∉ absent A V x := by simp [absent]
  have he' := congrArg (fun W : Finset ℕ => W.erase x) he
  simpa only [erase_insert (show x ∉ S from fun h => hn (hS h)),
    erase_insert (show x ∉ T from fun h => hn (hT h))] using he'

theorem mark_count (ha : Undirected A) (V : Finset ℕ) (j : ℕ) :
    (∑ x ∈ V, (absent A V x).card.choose j) ≤ (j+1)*(excluded A V j).card := by
  let F := excluded A V j
  have he : ∑ x ∈ V, (absent A V x).card.choose j =
      ∑ S ∈ F, (V.filter (fun x => S ∈ marked A V j x)).card := by
    simp_rw [card_filter]
    rw [sum_comm (s:=F)]
    apply sum_congr rfl
    intro x hx
    have ht : F.filter (fun S => S ∈ marked A V j x) = marked A V j x := by
      ext S
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
    rw [← card_filter,ht,card_marked]
  rw [he,Nat.mul_comm]
  calc
    _ ≤ ∑ _S ∈ F, (j+1) := by
      apply sum_le_sum
      intro S hs
      rw [← (excluded_order ha hs).2.1]
      apply card_le_card
      intro x hx
      obtain ⟨hv,hh⟩ := mem_filter.mp hx
      exact (marked_order ha hv hh).2.2.1
    _ = _ := by simp [F]

theorem exclusions (ha : Undirected A) (hv : V.Nonempty) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 0 < j ∧ 2*(j+1) < V.card) :
    2*(beta A V + ∑ j ∈ J, (excluded A V j).card) + 2 ≤ 2^V.card := by
  have hd : (J : Set ℕ).PairwiseDisjoint (excluded A V) := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro S hs ht
    have := (excluded_order ha hs).2.1
    have := (excluded_order ha ht).2.1
    omega
  rw [← card_biUnion hd]
  apply exclusion ha hv
  intro S hs
  obtain ⟨j,hj',ht⟩ := mem_biUnion.mp hs
  obtain ⟨hu,hn,he⟩ := excluded_order ha ht
  have := hj j hj'
  exact ⟨hu,by omega,by omega,he⟩

end HakimiBonds
