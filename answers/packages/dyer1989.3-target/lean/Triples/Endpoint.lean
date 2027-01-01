module

public import Triples.Interval
public import Mathlib.Data.Int.Interval

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {V : Type} [Fintype V]

/-- Assign each index its rank among the distinct entries. -/
lemma ranks (a : V → ℤ) (n : ℕ) (L : ℤ) (hc : Fintype.card V = n)
    (hi : Function.Injective a) (hl : ∀ i, L ≤ a i) :
    ∃ e : V ≃ Fin n, ∀ i, L + (e i).val ≤ a i := by
  let smaller (i : V) := univ.filter (fun j => a j < a i)
  have mem (i j : V) : j ∈ smaller i ↔ a j < a i := by simp [smaller]
  have lt (i : V) : (smaller i).card < n := by
    rw [← hc, ← card_univ]
    exact card_lt_card ((ssubset_iff_of_subset (subset_univ _)).2
      ⟨i, mem_univ _, by simp [mem]⟩)
  let r (i : V) : Fin n := ⟨_, lt i⟩
  have mono (i j : V) (h : a i < a j) : r i < r j := by
    have sub : smaller i ⊆ smaller j :=
      fun k hk => (mem j k).2 (lt_trans ((mem i k).1 hk) h)
    exact card_lt_card ((ssubset_iff_of_subset sub).2
      ⟨i, (mem j i).2 h, by simp [mem]⟩)
  have inj : Function.Injective r := by
    intro i j he
    apply hi
    rcases lt_trichotomy (a i) (a j) with h | h | h
    · exact False.elim ((mono i j h).ne he)
    · exact h
    · exact False.elim ((mono j i h).ne he.symm)
  refine ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).2
    ⟨inj, by simp [hc]⟩), ?_⟩
  intro i
  have sub : (smaller i).image a ⊆ Ico L (a i) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨hl j, (mem i j).1 hj⟩
  have ho := card_le_card sub
  rw [card_image_of_injective _ hi, Int.card_Ico] at ho
  change L + ((smaller i).card : ℤ) ≤ a i
  have := hl i
  omega

/-- Twice the sum of the lightest possible interval with the given lower limit. -/
lemma packing (a : V → ℤ) (n : ℕ) (L : ℤ) (hc : Fintype.card V = n)
    (hi : Function.Injective a) (hl : ∀ i, L ≤ a i) :
    2*(n : ℤ)*L + (n : ℤ)*(n-1) ≤ 2*∑ i, a i := by
  obtain ⟨e, he⟩ := ranks a n L hc hi hl
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hc,
    e.sum_comp (fun i => (i.val : ℤ))] at h
  linarith [sumIndex n]

lemma meanBound (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (h : ValidList a m T) :
    6*(T/4+1) + 9*(m : ℤ) - 3 ≤ 2*T := by
  obtain ⟨hc, hi, hb, hs⟩ := h
  have hl (i : V) : T/4+1 ≤ a i := by have := (hb i).1; omega
  have hsum := packing a (3*m) (T/4+1) hc hi hl
  rw [hs] at hsum
  push_cast at hsum
  apply (mul_le_mul_iff_of_pos_left (show 0 < (m : ℤ) by omega)).mp
  linarith

/-- Lower bound on the target under distinctness and the strict interval. See `thm:floor`. -/
theorem targetFloor (V : Type) [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (h : ValidList a m T) : 18*(m : ℤ)-6 < T := by
  have := meanBound a m T hm h
  omega

/-- The endpoint admits exactly the centered odd intervals up to relabelling. See `thm:endpoint`. -/
theorem endpoint (m : ℕ) (hm : 0 < m) :
    (∀ (V : Type) [Fintype V] (a : V → ℤ), ValidList a m (18*m) →
      m % 2 = 1 ∧ (∃ e : V ≃ Fin (3*m), ∀ i, a i = centred m (6*m) (e i)) ∧
      Nonempty (Parts a (18*m))) ∧
    (m % 2 = 1 → ValidList (centred m (6*m)) m (18*m) ∧
      Nonempty (Parts (centred m (6*m)) (18*m))) := by
  have canonical (ho : m % 2 = 1) :
      ValidList (centred m (6*m)) m (18*m) ∧ Nonempty (Parts (centred m (6*m)) (18*m)) := by
    obtain ⟨hi, hs, hsol⟩ := filler m (6*m) ho
    rw [show 3*(6*(m : ℤ)) = 18*m by ring] at hs hsol
    refine ⟨⟨Fintype.card_fin _, hi, ?_, hs⟩, hsol⟩
    intro i
    unfold centred
    omega
  refine ⟨?_, canonical⟩
  intro V _ a h
  have hm' := meanBound a m _ hm h
  have ho : m % 2 = 1 := by omega
  obtain ⟨⟨_, _, _, hsum⟩, hsol⟩ := canonical ho
  obtain ⟨hc, hi, hb, hs⟩ := h
  have hl (i : V) : (18*(m : ℤ))/4+1 ≤ a i := by have := (hb i).1; omega
  obtain ⟨e, he⟩ := ranks a (3*m) _ hc hi hl
  have hle (i : V) (_ : i ∈ univ) : centred m (6*m) (e i) ≤ a i := by
    have := he i
    unfold centred
    omega
  have heq : ∑ i, centred m (6*m) (e i) = ∑ i, a i := by
    rw [e.sum_comp (centred m (6*m)), hsum, hs]
  have he' (i : V) := ((sum_eq_sum_iff_of_le hle).mp heq i (mem_univ _)).symm
  exact ⟨ho, ⟨e, he'⟩, relabel e _ _ _ he' hsol⟩

end Triples
