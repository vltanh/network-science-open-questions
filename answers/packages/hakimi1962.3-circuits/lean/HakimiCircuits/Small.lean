module

public import HakimiCircuits.Optimize

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

variable {d σ τ : ℕ → ℕ} {D h : ℕ}

theorem select_small (r : ℕ → ℕ → Prop)
    (hmin : ∀ U : Finset ℕ, U.Nonempty → ∃ i ∈ U, ∀ j ∈ U, r i j)
    (k : ℕ) (U : Finset ℕ) :
    ∃ P ⊆ U, P.card ≤ k ∧ ∀ i ∈ U, i ∉ P → k ≤ P.card ∧ ∀ j ∈ P, r j i := by
  induction k generalizing U with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    rcases U.eq_empty_or_nonempty with h | h
    · subst U; exact ⟨∅,by simp⟩
    obtain ⟨a,ha,hlt⟩ := hmin U h
    obtain ⟨P,hp,hc,ho⟩ := ih (U.erase a)
    have hna : a ∉ P := fun x => notMem_erase _ _ (hp x)
    refine ⟨insert a P,insert_subset ha (Subset.trans hp (erase_subset a U)),?_,?_⟩
    · rw [card_insert_of_notMem hna]; omega
    intro i hi hn
    have hia : i ≠ a := fun e => hn (by simp [e])
    obtain ⟨hk,he⟩ := ho _ (mem_erase.mpr ⟨hia,hi⟩)
      (fun hh => hn (mem_insert_of_mem hh))
    rw [card_insert_of_notMem hna]
    refine ⟨by omega,?_⟩
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j; exact hlt i hi
    · exact he j h

theorem offer_below (d : ℕ → ℕ) (V : Finset ℕ) (s k : ℕ) :
    ∃ P ⊆ V, P.card ≤ 2*s*(k+1) ∧
      ∀ i ∈ V, i ∉ P → ∀ q ≤ k, q ≤ d i →
        2*s ≤ (P.filter (fun j => q ≤ d j ∧ d j ≤ d i)).card := by
  have hm : ∀ q : ℕ, ∃ P ⊆ V.filter (fun i => q ≤ d i), P.card ≤ 2*s ∧
      ∀ i ∈ V.filter (fun i => q ≤ d i), i ∉ P →
        2*s ≤ P.card ∧ ∀ j ∈ P, d j ≤ d i :=
    fun q => select_small (fun i j => d i ≤ d j)
      (fun U h => U.exists_min_image d h) (2*s) (V.filter (fun i => q ≤ d i))
  choose X hsub hcard hlow using hm
  let P := (range (k+1)).biUnion X
  have hinc (q) (hq : q ≤ k) : X q ⊆ P :=
    fun i hi => mem_biUnion.mpr ⟨q,mem_range.mpr (by omega),hi⟩
  refine ⟨P,?_,?_,?_⟩
  · intro i hi
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (hsub q h)).1
  · refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _ ∈ range (k+1), 2*s := sum_le_sum fun i _ => hcard i
      _ = _ := by simp [mul_comm]
  intro i hi hout q hq hqi
  obtain ⟨hc,ht⟩ := hlow q i (mem_filter.mpr ⟨hi,hqi⟩) (fun h => hout (hinc q hq h))
  refine le_trans hc (card_le_card ?_)
  intro j hj
  exact mem_filter.mpr ⟨hinc q hq hj,(mem_filter.mp (hsub _ hj)).2,ht _ hj⟩

theorem offers_small (d : ℕ → ℕ) (V : Finset ℕ) (s : ℕ) :
    ∃ P, Offers P V d s ∧ P.card ≤ 2*s*(s+2) := by
  obtain ⟨P,hp,hc,hl⟩ := offer_below d V s s
  obtain ⟨Q,hq,hd,hu⟩ := select_small (fun i j => d j ≤ d i)
    (fun U h => U.exists_max_image d h) (2*s) V
  refine ⟨P ∪ Q,⟨union_subset hp hq,?_,?_⟩,?_⟩
  · intro i hi hout
    refine le_trans (hl i hi (fun h => hout (mem_union_left Q h))
      (min s (d i)) (min_le_left _ _) (min_le_right _ _)) (card_le_card ?_)
    intro j hj
    exact mem_filter.mpr ⟨mem_union_left Q (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  · intro i hi hout
    obtain ⟨h1,h2⟩ := hu i hi (fun h => hout (mem_union_right P h))
    exact le_trans h1 (card_le_card fun j hj => mem_filter.mpr ⟨mem_union_right P hj,h2 _ hj⟩)
  · have := card_union_le P Q
    nlinarith

end HakimiCircuits
