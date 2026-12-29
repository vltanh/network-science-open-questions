module

public import LateClique.Rising

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j i r : ℕ} {E U : EdgeSet k}

variable {p : Fin k × Fin k}

/-- Exponent for the tail recurrence. The first two deletions have no cost in rank. -/
def exponent (E U : EdgeSet k) := min k (k + 2 - (#E - #U))

lemma hidden_star {x : Fin k} (hx : x ∈ (support U)ᶜ) : star E x ⊆ E \ U := by
  intro p hp
  obtain ⟨he,hx'⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨he,fun hu => (mem_compl.mp hx) (mem_support.mpr ⟨p,hu,hx'⟩)⟩

lemma stars_inter (he : Target d E) {x y : Fin k} (hxy : x ≠ y) :
    #(star E x ∩ star E y) ≤ 1 := by
  suffices star E x ∩ star E y ⊆ {(min x y,max x y)} by
    simpa using card_le_card this
  rintro ⟨u,v⟩ h
  obtain ⟨hx,hy⟩ := mem_inter.mp h
  have hh : u < v := he.1 _ (mem_filter.mp hx).1
  have hx' : x = u ∨ x = v := (mem_filter.mp hx).2
  have hy' : y = u ∨ y = v := (mem_filter.mp hy).2
  simp only [mem_singleton,Prod.mk.injEq]
  grind

lemma exponent_le (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) :
    exponent E U ≤ #(support U) := by
  have ha : #(support U)ᶜ = k - #(support U) := by rw [card_compl,Fintype.card_fin]
  have ht := card_sdiff_of_subset hu
  unfold exponent
  by_cases h : 3 ≤ #(support U)ᶜ
  · have h1 := Nat.mul_le_mul_left (k - #(support U)) hd
    rw [Nat.sub_mul _ _ d,← he.size (by omega)] at h1
    have h2 := he.handshake hu
    omega
  by_cases h1 : 1 < #(support U)ᶜ
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h1
    have h2 := card_le_card (union_subset (hidden_star (E:=E) hx) (hidden_star hy))
    have h3 := card_union_add_card_inter (star E x) (star E y)
    rw [he.2,he.2] at h3
    have h4 := stars_inter he hxy
    omega
  by_cases h0 : 0 < #(support U)ᶜ
  · obtain ⟨x,hx⟩ := card_pos.mp h0
    have h2 := card_le_card (hidden_star (E:=E) hx)
    rw [he.2] at h2
    omega
  omega

lemma exponent_step (E : EdgeSet k) (hp : p ∈ U) :
    exponent E U = exponent E (U.erase p) ∨
    exponent E U = exponent E (U.erase p) + 1 := by
  unfold exponent
  rw [card_erase_of_mem hp]
  omega

lemma exponent_child (hp : p ∈ E) : exponent E (E.erase p) = k := by
  rw [exponent,card_erase_of_mem hp]
  omega

lemma exponent_grandchild (hp : p ∈ E) {q : Fin k × Fin k} (hq : q ∈ E.erase p) :
    exponent E ((E.erase p).erase q) = k := by
  rw [exponent,card_erase_of_mem hq,card_erase_of_mem hp]
  omega

end LateClique
