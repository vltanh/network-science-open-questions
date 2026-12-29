module

public import LateClique.ComponentMoments

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}

lemma piece_position (h : onePiece G T) (hs : separated G S) :
    T ⊆ S ∨ T ⊆ Sᶜ := by
  by_cases ht : (T ∩ S).Nonempty
  · left
    by_contra hn
    have h₁ : T ∩ S ⊂ T := ⟨inter_subset_left,fun he => hn (he.trans inter_subset_right)⟩
    obtain ⟨x,hx,y,hy,hy',hxy⟩ := h.2 _ ht h₁
    exact hs x (mem_inter.mp hx).2 y (fun h' => hy' (mem_inter.mpr ⟨hy,h'⟩)) hxy
  right
  exact fun x hx => mem_compl.mpr fun he => ht ⟨x,mem_inter.mpr ⟨hx,he⟩⟩

lemma outside_at_least (hs : separated G S) (hu : 2*#S ≤ n) :
    #S ≤ outsideSize G := by
  have hh : (univ.filter (onePiece G)).sup card ≤ n-#S := by
    apply Finset.sup_le
    intro T hT
    rcases piece_position (mem_filter.mp hT).2 hs with h|h
    · exact (card_le_card h).trans (by omega)
    simpa only [card_compl,Fintype.card_fin] using card_le_card h
  unfold outsideSize
  omega

lemma short_of_outside (hs : Simple G) (hk : 1 ≤ k) (hn : 2*k ≤ n/2+2)
    (hr : k ≤ outsideSize G) :
    ∃ S : Finset (Fin n), k ≤ #S ∧ 2*#S ≤ n ∧ separated G S := by
  let A := univ.filter (fun S : Finset (Fin n) => separated G S ∧ #S < k)
  have ha : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [separated],hk⟩⟩
  have hm : k ≤ n := hr.trans (Nat.sub_le _ _)
  obtain ⟨S,hS,hmax⟩ := exists_max_image A card ha
  obtain ⟨hg,hl⟩ := (mem_filter.mp hS).2
  have hc : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
  have hp : ¬onePiece G Sᶜ := by
    intro h
    have hh : #Sᶜ ≤ (univ.filter (onePiece G)).sup card :=
      le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [card_compl,Fintype.card_fin] at hh
    unfold outsideSize at hr
    omega
  obtain ⟨T,ht,hT,hu,he⟩ := proper_side hs (separated_compl hs hg) hc hp
  rw [Fintype.card_fin] at hu
  by_cases h₁ : k ≤ #T
  · exact ⟨T,h₁,hu,he⟩
  have hd : Disjoint S T := disjoint_left.mpr fun _ hx hy => mem_compl.mp (ht hy) hx
  have ht' := card_pos.mpr hT
  have hj := card_union_of_disjoint hd
  have hu' := separated_union hg he
  refine ⟨S ∪ T,?_,by omega,hu'⟩
  by_contra! h₂
  have hh := hmax _ (mem_filter.mpr ⟨mem_univ _,hu',h₂⟩)
  omega

lemma tail_remainder (hs : Simple G) (hn : 4*k ≤ n) (hr : k < outsideSize G) (η : ℝ) :
    1 ≤ remainder k η G := by
  obtain ⟨S,hl,hu,h⟩ := short_of_outside hs (Nat.succ_pos k) (by omega) hr
  exact short_remainder h hl hu η

lemma merge_cuts (h : S ∈ cutSets k G) (g : T ∈ cutSets k G) (hne : T ≠ S) :
    separated G (S ∪ T) ∧ k < #(S ∪ T) ∧ #(S ∪ T) ≤ 2*k := by
  obtain ⟨h₁,h₂⟩ := cutSets_mem.mp h
  obtain ⟨g₁,g₂⟩ := cutSets_mem.mp g
  refine ⟨separated_union h₂ g₂,?_,(card_union_le S T).trans (by omega)⟩
  by_contra! hh
  have he := eq_of_subset_of_card_le (show S ⊆ S ∪ T from subset_union_left)
    (by rw [h₁]; exact hh)
  exact hne (eq_of_subset_of_card_le (union_eq_left.mp he.symm) (by omega))

lemma outside_unique (hs : Simple G) (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (hr : outsideSize G = k) :
    ∃ S : Finset (Fin n), S ∈ cutSets k G ∧ ∀ T ∈ cutSets k G, T = S := by
  obtain ⟨S,hl,hu,h⟩ := short_of_outside hs hk (by omega) hr.ge
  have hh := outside_at_least h hu
  have he : S ∈ cutSets k G := cutSets_mem.mpr ⟨by omega,h⟩
  refine ⟨S,he,?_⟩
  intro T ht
  by_contra hne
  obtain ⟨hg,h₁,h₂⟩ := merge_cuts he ht hne
  have := outside_at_least hg (by omega)
  omega

def middleCuts (k : ℕ) (η : ℝ) (G : Graph (Fin n)) :=
  (univ.filter (separated G)).filter fun S => #S ∈ middle n k η

lemma middleCuts_card (k : ℕ) (η : ℝ) (G : Graph (Fin n)) :
    (#(middleCuts k η G):ℝ) ≤ remainder k η G := by
  rw [remainder]
  apply le_add_of_nonneg_of_le (indicator_nonneg _ _)
  rw [middleCuts,← sum_card_fiberwise_eq_card_filter]
  push_cast
  apply sum_le_sum
  intro i _
  unfold cutNumber
  apply Nat.cast_le.mpr
  apply card_le_card
  intro S h
  obtain ⟨h,e⟩ := mem_filter.mp h
  exact cutSets_mem.mpr ⟨e,(mem_filter.mp h).2⟩

lemma middleCuts_injection (hS : S ∈ cutSets k G)
    (hn : 4*k ≤ n) (hη : 2*(k:ℝ) ≤ η*n) :
    #(cutSets k G) ≤ 2^k * #(middleCuts k η G)+1 := by
  have hs := (cutSets_mem.mp hS).1
  rw [← card_erase_add_one hS,← show 2^#S = 2^k by rw [hs],← card_powerset,
    ← card_product]
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun T => (T ∩ S,S ∪ T))
  · intro T ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    obtain ⟨hh,hl,hu⟩ := merge_cuts hS ht hne
    have h : (#(S ∪ T):ℝ) ≤ η*n := le_trans (by exact_mod_cast hu) hη
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans (by omega)⟩,h⟩⟩⟩
  intro T _ U _ he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  ext x
  by_cases hx : x ∈ S
  · simpa only [mem_inter,hx,and_true] using
      (show x ∈ T ∩ S ↔ x ∈ U ∩ S by rw [h₁])
  simpa only [mem_union,hx,false_or] using
    (show x ∈ S ∪ T ↔ x ∈ S ∪ U by rw [h₂])

end LateClique
