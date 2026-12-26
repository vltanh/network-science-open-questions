module

public import FactorObstructions.Color

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace FactorObstructions.Barrier

universe u

variable {W : Type u} {I : Type*} [Fintype W] [Fintype I] {H : SimpleGraph W}
  {f : W → Option I} {v u : W} {i j : I}

noncomputable def join (f : W → Option I) (v : W) (i j : I) (u : W) :=
  if u = v ∨ f u = some j then some i else f u

omit [Fintype W] [Fintype I] in
lemma joins (hf : Coherent H f)
    (ht : ∀ u, H.Adj v u → f u = none ∨ f u = some i ∨ f u = some j) :
    Coherent H (join f v i j) := by
  have h (u) (ha : H.Adj v u) : join f v i j u = none ∨ join f v i j u = some i := by
    unfold join
    split
    · exact .inr rfl
    rcases ht u ha with hu|hu|hu
    · exact .inl hu
    · exact .inr hu
    tauto
  intro a b ha
  by_cases he : a = v
  · subst a
    have hh : join f v i j v = some i := by simp [join]
    rw [hh]
    rcases h b ha with hb|hb <;> simp [hb]
  by_cases hb : b = v
  · subst b
    have hh : join f v i j v = some i := by simp [join]
    rw [hh]
    rcases h a ha.symm with hu|hu <;> simp [hu]
  rcases hf _ _ ha with hu|hu|hu <;> simp [join,hu,he,hb]

omit [Fintype I] in
lemma count_drop (hv : f v = none) (i j : I) :
    count (join f v i j) none + 1 = count f none := by
  have he : (univ.filter fun u => join f v i j u = none) =
      (univ.filter fun u => f u = none).erase v := by
    ext u
    simp only [mem_filter,mem_erase,mem_univ,true_and]
    by_cases hu : u = v
    · simp [join,hu]
    by_cases hj : f u = some j <;> simp [join,hu,hj]
  rw [count,count,he]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _,hv⟩)

omit [Fintype I] in
lemma count_same (f : W → Option I) (v : W) {k : I} (hi : k ≠ i) (j : I) :
    count (join f v i j) (some k) ≤ count f (some k) := by
  apply card_le_card
  intro u hu
  obtain ⟨hm,ha⟩ := mem_filter.mp hu
  unfold join at ha
  split at ha
  · exact (hi (Option.some.inj ha).symm).elim
  exact mem_filter.mpr ⟨hm,ha⟩

omit [Fintype I] in
lemma count_move (f : W → Option I) (v : W) (h : i ≠ j) :
    count (join f v i j) (some j) = 0 := by
  have hn (u) : join f v i j u ≠ some j := by
    unfold join
    split
    · exact fun he => h (Option.some.inj he)
    tauto
  simp [count,hn]

omit [Fintype I] in
lemma count_target (f : W → Option I) (v : W) (i j : I) :
    count (join f v i j) (some i) ≤ count f (some i) +
      (if i = j then 0 else count f (some j)) + 1 := by
  let A := univ.filter fun u => f u = some i
  let B := univ.filter fun u => f u = some j
  have hs : (univ.filter fun u => join f v i j u = some i) ⊆ insert v (A ∪ B) := by
    intro u hu
    simp only [A,B,mem_insert,mem_union,mem_filter,mem_univ,true_and]
    have he := (mem_filter.mp hu).2
    unfold join at he
    split at he <;> tauto
  have hh := (card_le_card hs).trans (card_insert_le _ _)
  by_cases he : i = j
  · subst j
    simpa [count,A,B] using hh
  rw [ite_eq_right he]
  exact hh.trans (Nat.add_le_add_right (card_union_le A B) _)

lemma pairs_bound (f : W → Option I) (v : W) (i j : I) :
    (∑ k, count (join f v i j) (some k) / 2) ≤ (∑ k, count f (some k) / 2) + 1 := by
  let F (k : I) := count (join f v i j) (some k) / 2
  let K (k : I) := count f (some k) / 2
  have hb : (∑ k ∈ ({i,j} : Finset I), F k) ≤ (∑ k ∈ ({i,j} : Finset I), K k) + 1 := by
    have ht := count_target f v i j
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte,add_zero] at ht
      simp only [F,K,insert_eq_of_mem (mem_singleton_self _),sum_singleton]
      omega
    rw [sum_pair h,sum_pair h]
    simp only [F,K,count_move f v h]
    rw [ite_eq_right h] at ht
    omega
  have hh : (∑ k ∈ ({i,j} : Finset I)ᶜ, F k) ≤ ∑ k ∈ ({i,j} : Finset I)ᶜ, K k := by
    refine sum_le_sum fun k hk => ?_
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk
    exact Nat.div_le_div_right (count_same f v hk.1 j)
  change (∑ k, F k) ≤ (∑ k,K k) + 1
  rw [← sum_add_sum_compl {i,j} F,← sum_add_sum_compl {i,j} K]
  omega

lemma cost_bound (hv : f v = none) (i j : I) : cost (join f v i j) ≤ cost f := by
  have := pairs_bound f v i j
  have := count_drop hv i j
  unfold cost
  omega

end FactorObstructions.Barrier
