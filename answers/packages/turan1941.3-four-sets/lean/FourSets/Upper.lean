module

public import FourSets.Basic

public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

private def Build (n e t : ℕ) : Prop :=
  ∀ V : Pts, #V = n → ∃ E, Uniform V E ∧ #E = e ∧ Large E t

private theorem build_of_block {n t : ℕ} (G : Finset (Finset (Fin n)))
    (hu : ∀ f ∈ G, #f = 4)
    (hh : ∀ A ∈ (univ : Finset (Fin n)).powerset,
      (∀ f ∈ G, ∃ x ∈ A, x ∈ f) → t ≤ #A) : Build n #G t := by
  intro V hv
  let e := (equivFinOfCardEq hv).symm
  let j : Fin n ↪ ℕ :=
    ⟨fun x => (e x).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨G.image (map j), ?_, card_image_of_injective _ (map_injective j), ?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    refine ⟨?_, (card_map _).trans (hu _ hg)⟩
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact (e y).property
  · intro T ht
    let A := univ.filter (fun i => j i ∈ T)
    have hA : A.image j ⊆ T := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    refine le_trans (hh A (mem_powerset.mpr (subset_univ _)) ?_) ?_
    · intro f hf
      obtain ⟨x,hx,hxf⟩ := ht (f.map j) (mem_image_of_mem _ hf)
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hxf
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,hi⟩
    · simpa [card_image_of_injective _ j.injective] using card_le_card hA

private def complete : Finset (Finset (Fin 5)) :=
  {{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}}

private def fano : Finset (Finset (Fin 7)) :=
  {{2,4,5,6}, {3,5,6,0}, {4,6,0,1}, {5,0,1,2}, {6,1,2,3}, {0,2,3,4}, {1,3,4,5}}

set_option maxHeartbeats 1200000 in
private theorem build5 : Build 5 5 2 := by
  have h : #complete = 5 := by decide +kernel
  exact h ▸ (build_of_block (t := 2) complete (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 2500000 in
private theorem build7 : Build 7 7 3 := by
  have h : #fano = 7 := by decide +kernel
  exact h ▸ (build_of_block (t := 3) fano (by decide +kernel) (by decide +kernel))


private theorem Build.join {n e t n' e' t' : ℕ} (a : Build n e t)
    (b : Build n' e' t') : Build (n+n') (e+e') (t+t') := by
  intro V hv
  obtain ⟨A,ha,hca⟩ := exists_subset_card_eq (show n ≤ #V by omega)
  have hb := card_sdiff_add_card_eq_card ha
  obtain ⟨E,he,hce,hlt⟩ := a A hca
  obtain ⟨G,hg,hcg,hlg⟩ := b (V \ A) (by omega)
  have hd : Disjoint A (V \ A) := sdiff_disjoint.symm
  have hu := he.union hg
  rw [union_sdiff_of_subset ha] at hu
  refine ⟨E ∪ G,hu,by rw [card_union_of_disjoint (he.separate hg hd), hce, hcg], ?_⟩
  intro T ht
  have htE : Covers T E := fun _ h => ht _ (mem_union_left _ h)
  have htG : Covers T G := fun _ h => ht _ (mem_union_right _ h)
  have h₁ := hlt _ (covers_restrict he htE)
  have h₂ := hlg _ (covers_restrict hg htG)
  have hd' : Disjoint (T ∩ A) (T ∩ (V \ A)) :=
    hd.mono inter_subset_right inter_subset_right
  have h₃ : #(T ∩ A ∪ T ∩ (V \ A)) ≤ #T :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint hd'] at h₃
  omega

private theorem build_all (m : ℕ) (hm : 0 < m) : Build (7*m+3) (7*m+3) (3*m+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      exact build5.join build5
    · rw [show 7*(m+1)+3 = 7*m+3+7 by omega, show 3*(m+1)+1 = 3*m+1+3 by omega]
      exact (ih (by omega)).join build7

theorem upper (hm : 0 < m) (hv : #V = 7*m+3) :
    ∃ E, Uniform V E ∧ Turan V E (4*m+3) ∧ #E = 7*m+3 := by
  obtain ⟨E, hu, he, hl⟩ := build_all m hm V hv
  exact ⟨E,hu,(transversal_iff hu (by omega)).mpr (by
    rw [show #V - (4*m+3) + 1 = 3*m+1 by omega]
    exact hl),he⟩

end FourSets
