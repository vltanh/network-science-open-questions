module

public import SparseColours.VectorEarly
public import SparseColours.Planted

/-! Planting the unique complete graph of a prescribed size. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.VectorLaw
open Occ

variable {V : Type} {S T : Finset V} {z : Word V}

/-- All the edges of the complete graph on S occur in the word. -/
def completeOn (S : Finset V) (z : Word V) : Prop :=
  ∀ a ∈ S.powersetCard 2, a ∈ z

/-- Retain a simple word where any clique as large as S must equal S. -/
def uniqueAt (S : Finset V) (z : Word V) : ℝ :=
  if z.Nodup ∧ ∀ T : Finset V, T.card = S.card → completeOn T z → T = S then 1 else 0

private def tag (S : Finset V) (z : Word V) :=
  copyWeight (S.powersetCard 2) z * uniqueAt S z

private theorem tag_spec (h : tag S z ≠ 0) :
    tag S z = 1 ∧ z.Nodup ∧ completeOn S z ∧
      ∀ T : Finset V, T.card = S.card → completeOn T z → T = S := by
  unfold tag uniqueAt at h ⊢
  split at h
  · rename_i he
    have hc : completeOn S z := by
      intro a ha
      by_contra hn
      have hz : copyWeight (S.powersetCard 2) z = 0 :=
        prod_eq_zero ha (by rw [Multiset.count_eq_zero.mpr hn,Nat.cast_zero])
      exact h (by rw [hz,zero_mul])
    have ho : copyWeight (S.powersetCard 2) z = 1 :=
      prod_eq_one fun _ ha => by rw [Multiset.count_eq_one_of_mem he.1 (hc _ ha),Nat.cast_one]
    exact ⟨by rw [ite_eq_left he,ho,one_mul],he.1,hc,he.2⟩
  · exact (h (mul_zero _)).elim

private theorem pair_mem {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    {u,v} ∈ S.powersetCard 2 := by
  refine mem_powersetCard.mpr ⟨?_,card_pair hne⟩
  intro w hw
  rcases mem_insert.mp hw with h|h
  · exact h ▸ hu
  · exact (mem_singleton.mp h) ▸ hv

variable [Fintype V] {p : ℕ} [NeZero p]

theorem valid_clique (S : Finset V) : validEdges (S.powersetCard 2) := by
  intro a ha
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ha).2
  exact ⟨⟨(u,v),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩⟩,rfl⟩

theorem clique_failure {x : Graph V} (hs : S.card = p+1)
    (hc : completeOn S (x.map key)) : 0 < opt p x := by
  by_contra! h
  obtain ⟨c,hc'⟩ := (feasible_iff _).mp h
  obtain ⟨u,hu,v,hv,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (univ : Finset (Fin p)).card < S.card by simp [hs])
    (f:=c) (fun _ _ => mem_univ _)
  obtain ⟨e,he',hkey⟩ := Multiset.mem_map.mp (hc _ (pair_mem hu hv hn))
  have h₁ : e.val.1 ∈ ({u,v} : Finset V) := by rw [← hkey]; simp [key]
  have h₂ : e.val.2 ∈ ({u,v} : Finset V) := by rw [← hkey]; simp [key]
  simp only [mem_insert,mem_singleton] at h₁ h₂
  apply hc' e he'
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] <;> simp [he]

/-- No word is counted for two different vertex sets. -/
theorem unique_sum (x : Graph V) :
    (∑ S ∈ univ.powersetCard (p+1), copyWeight (S.powersetCard 2) (x.map key) *
      uniqueAt S (x.map key)) ≤ if (x.map key).Nodup then 1-feasible p 0 x else 0 := by
  change (∑ S ∈ univ.powersetCard (p+1), tag S (x.map key)) ≤ _
  by_cases h : ∃ S ∈ univ.powersetCard (p+1), tag S (x.map key) ≠ 0
  · obtain ⟨S,hs,ht⟩ := h
    obtain ⟨ho,hd,hc,hu⟩ := tag_spec ht
    have hf := clique_failure (mem_powersetCard.mp hs).2 hc
    have hh (T) (hT : T ∈ univ.powersetCard (p+1)) (hne : T ≠ S) : tag T (x.map key) = 0 := by
      by_contra h'
      exact hne (hu T ((mem_powersetCard.mp hT).2.trans (mem_powersetCard.mp hs).2.symm)
        (tag_spec h').2.2.1)
    rw [sum_eq_single_of_mem S hs hh,ho,ite_eq_left hd,feasible,ite_eq_right hf.not_ge,sub_zero]
  · push Not at h
    rw [sum_eq_zero h]
    unfold feasible
    split_ifs <;> norm_num

private theorem avoids {x : Graph V}
    (ha : ∀ v ∈ S, degree (incident v) x = 0) {a : Finset V} (hm : a ∈ x.map key) :
    Disjoint a S := by
  obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp hm
  apply disjoint_left.mpr
  intro v hv hvs
  apply degree_miss (ha v hvs) e he
  simpa [key,incident] using hv

omit [Fintype V] in
private theorem separate {a : Finset V} (ha : a ∈ S.powersetCard 2)
    (hb : a ⊆ T) (hd : Disjoint S T) : False := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < a.card by omega)
  exact disjoint_left.mp hd (hs hu) (hb hu)

private theorem complete_elsewhere {x : Graph V} (ha : ∀ v ∈ S, degree (incident v) x = 0)
    (hc : completeOn T ((S.powersetCard 2).val + x.map key)) (ht : ¬ T ⊆ S) :
    completeOn T (x.map key) := by
  obtain ⟨u,hu,hout⟩ := not_subset.mp ht
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro v hv hvt
    have hne : u ≠ v := fun he => hout (he.symm ▸ hv)
    rcases Multiset.mem_add.mp (hc _ (pair_mem hu hvt hne)) with he|he
    · rw [mem_val] at he
      exact hout ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
    · exact disjoint_left.mp (avoids ha he) (by simp : v ∈ ({u,v} : Finset V)) hv
  intro a ha'
  rcases Multiset.mem_add.mp (hc a ha') with he|he
  · rw [mem_val] at he
    exact (separate he (mem_powersetCard.mp ha').1 hd).elim
  · exact he

private theorem planted_unique (hs : S.card = p+1) {x : Graph V}
    (ha : ∀ v ∈ S, degree (incident v) x = 0) (hd : (x.map key).Nodup) (hf : opt p x ≤ 0) :
    uniqueAt S ((S.powersetCard 2).val + x.map key) = 1 := by
  unfold uniqueAt
  apply ite_eq_left
  constructor
  · refine Multiset.nodup_add.mpr ⟨Finset.nodup _,hd,Multiset.disjoint_left.mpr ?_⟩
    intro a he he'
    rw [mem_val] at he
    exact separate he le_rfl (avoids ha he').symm
  · intro T hT hc
    by_cases ht : T ⊆ S
    · exact eq_of_subset_of_card_le ht (by omega)
    exact ((clique_failure (hT.trans hs) (complete_elsewhere ha hc ht)).not_ge hf).elim

def touches (S : Finset V) (x : Graph V) : ℝ :=
  ∑ v ∈ S, (degree (incident v) x : ℝ)

/-- Losing a valid planted configuration requires a repetition, an edge at one
of the planted vertices, or failure of the remaining word to admit p colours. -/
theorem planted_bound (hs : S.card = p+1) (x : Graph V) :
    (if (x.map key).Nodup then (1:ℝ) else 0) - touches S x - (1-feasible p 0 x) ≤
      uniqueAt S ((S.powersetCard 2).val + x.map key) := by
  have hp : 0 ≤ touches S x := sum_nonneg (fun _ _ => by positivity)
  have hu : 0 ≤ uniqueAt S ((S.powersetCard 2).val + x.map key) := by
    unfold uniqueAt; split <;> norm_num
  by_cases hd : (x.map key).Nodup
  · rw [ite_eq_left hd, feasible]
    by_cases hf : opt p x ≤ 0
    · rw [ite_eq_left hf]
      by_cases ha : ∀ v ∈ S, degree (incident v) x = 0
      · rw [planted_unique hs ha hd hf]
        linarith only [hp]
      · push Not at ha
        obtain ⟨v,hv,hv'⟩ := ha
        have hh : 1 ≤ touches S x :=
          (show (1:ℝ) ≤ degree (incident v) x by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv').trans
            (single_le_sum (f:=fun w => (degree (incident w) x:ℝ)) (fun _ _ => by positivity) hv)
        linarith only [hu,hh]
    · rw [ite_eq_right hf]
      linarith only [hu,hp]
  · rw [ite_eq_right hd,feasible]
    split <;> linarith only [hu,hp]

end SparseColours.VectorLaw
