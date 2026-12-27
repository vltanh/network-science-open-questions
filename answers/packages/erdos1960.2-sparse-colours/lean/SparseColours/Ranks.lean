module

public import SparseColours.Peeling
public import Mathlib.Order.Interval.Finset.Nat

/-! Counts for retained order statistics in a uniform edge permutation. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

theorem rank_sets (M m l r : ℕ) (h : m < M) :
    (rankSets M m l r).card = m.choose l * (M - (m+1)).choose r := by
  let L := Finset.range m
  let R := Finset.Ico (m+1) M
  let prod := (L.powersetCard l) ×ˢ (R.powersetCard r)
  have hc : prod.card = m.choose l * (M - (m+1)).choose r := by
    simp [prod, L, R, Finset.card_powersetCard]
  have dec (s t : Finset ℕ) (hs : s ⊆ L) (ht : t ⊆ R) :
      (insert m (s ∪ t)) ∩ L = s ∧ (insert m (s ∪ t)) ∩ R = t ∧
      (insert m (s ∪ t)).card = s.card + t.card + 1 := by
    have s' : ∀ a ∈ s, a < m := fun _ ha => Finset.mem_range.mp (hs ha)
    have t' : ∀ a ∈ t, m+1 ≤ a := fun _ ha => (Finset.mem_Ico.mp (ht ha)).1
    have hst : Disjoint s t := Finset.disjoint_left.mpr fun a ha hb => by
      have := s' a ha
      have := t' a hb
      omega
    have hm : m ∉ s ∪ t := by
      rw [Finset.mem_union]
      rintro (hs | ht)
      · exact (Nat.lt_irrefl _) (s' m hs)
      · have := t' m ht
        omega
    refine ⟨?_, ?_, ?_⟩
    · ext a
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, L, Finset.mem_range]
      grind
    · ext a
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, R, Finset.mem_Ico]
      have : a ∈ t → m+1 ≤ a ∧ a < M := fun ha => Finset.mem_Ico.mp (ht ha)
      grind
    · rw [Finset.card_insert_of_notMem hm, Finset.card_union_of_disjoint hst]
  have props (p : Finset ℕ × Finset ℕ) (hp : p ∈ prod) :
      p.1 ⊆ L ∧ p.1.card = l ∧ p.2 ⊆ R ∧ p.2.card = r := by
    simpa [prod, Finset.mem_powersetCard, and_assoc] using hp
  rw [← hc, eq_comm]
  apply Finset.card_bij (fun p _ => insert m (p.1 ∪ p.2))
  · intro p hp
    obtain ⟨hL,hl,hR,hr⟩ := props p hp
    obtain ⟨dL,_,dc⟩ := dec _ _ hL hR
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      Finset.mem_insert_self _ _, ?_⟩
    · intro a ha
      rw [Finset.mem_insert, Finset.mem_union] at ha
      apply Finset.mem_range.mpr
      rcases ha with rfl | ha | ha
      · exact h
      · exact (Finset.mem_range.mp (hL ha)).trans h
      · exact (Finset.mem_Ico.mp (hR ha)).2
    · rw [dc, hl, hr]
    · exact (congrArg Finset.card dL).trans hl
  · intro p hp z hz heq
    obtain ⟨hL,_,hR,_⟩ := props p hp
    obtain ⟨hL',_,hR',_⟩ := props z hz
    obtain ⟨dL,dR,_⟩ := dec _ _ hL hR
    obtain ⟨dL',dR',_⟩ := dec _ _ hL' hR'
    apply Prod.ext
    · exact dL.symm.trans ((congrArg (· ∩ L) heq).trans dL')
    · exact dR.symm.trans ((congrArg (· ∩ R) heq).trans dR')
  · intro s hs
    obtain ⟨hs,hm,hl⟩ := Finset.mem_filter.mp hs
    obtain ⟨hrange,hs⟩ := Finset.mem_powersetCard.mp hs
    have heq : insert m ((s ∩ L) ∪ (s ∩ R)) = s := by
      ext a
      have : a ∈ s → a < M := fun ha => Finset.mem_range.mp (hrange ha)
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        L, R, Finset.mem_range, Finset.mem_Ico]
      grind
    refine ⟨(s ∩ L, s ∩ R), ?_, heq⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hl⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩⟩
    have he := (dec (s ∩ L) (s ∩ R) Finset.inter_subset_right Finset.inter_subset_right).2.2
    change (s ∩ L).card = l at hl
    rw [heq, hs, hl] at he
    change (s ∩ R).card = r
    omega

end

end SparseColours
