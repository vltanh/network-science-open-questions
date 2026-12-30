module

public import SparseColours.VectorClique
public import SparseColours.DeviationDefs

/-! Four-clique counts and a certificate for the cost of every three-colouring. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Tetra
open Occ VectorLaw

variable {V : Type} {S T : Finset V} {z : Word V} {j : ℕ}

def mono (c : V → Fin 3) (a : Finset V) : Prop :=
  ∀ u ∈ a, ∀ v ∈ a, c u = c v

private theorem mono_pair (c : V → Fin 3) (u v : V) :
    mono c {u,v} ↔ c u = c v := by
  simp only [mono,mem_insert,mem_singleton]
  grind

/-- The number of monochromatic edges in an unoriented word. -/
def payment (c : V → Fin 3) (z : Word V) := (z.filter (mono c)).card

theorem payment_clique (hs : S.card = 4) (c : V → Fin 3) :
    1 ≤ payment c (S.powersetCard 2).val := by
  obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (univ : Finset (Fin 3)).card < S.card by simp [hs])
    (f:=c) (fun _ _ => mem_univ _)
  apply Multiset.card_pos_iff_exists_mem.mpr
  refine ⟨{u,v},Multiset.mem_filter.mpr ⟨?_,(mono_pair c u v).mpr he⟩⟩
  rw [mem_val]
  refine mem_powersetCard.mpr ⟨?_,card_pair hne⟩
  intro w hw
  rcases mem_insert.mp hw with h|h
  · exact h ▸ hu
  · exact (mem_singleton.mp h) ▸ hv

private theorem separate {a : Finset V} (ha : a ∈ S.powersetCard 2)
    (hd : Disjoint a S) : False := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < a.card by omega)
  exact disjoint_left.mp hd hu (hs hu)

/-- Planting on unused vertices creates no mixed four-clique. -/
private theorem only_new_copy (hs : S.card = 4) (ht : T.card = 4)
    (hx : ∀ a ∈ z, Disjoint a S) (hc : completeOn T ((S.powersetCard 2).val + z)) :
    T = S ∨ completeOn T z := by
  by_cases h : T ⊆ S
  · exact Or.inl (eq_of_subset_of_card_le h (by omega))
  obtain ⟨u,hu,hout⟩ := not_subset.mp h
  have hd : Disjoint T S := by
    apply disjoint_left.mpr
    intro v hvt hv
    have hne : u ≠ v := fun he => hout (he.symm ▸ hv)
    have hm : {u,v} ∈ T.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_,card_pair hne⟩
      intro w hw
      rcases mem_insert.mp hw with e|e
      · exact e ▸ hu
      · exact (mem_singleton.mp e) ▸ hvt
    rcases Multiset.mem_add.mp (hc _ hm) with he|he
    · rw [mem_val] at he
      exact hout ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
    · exact disjoint_left.mp (hx _ he) (by simp : v ∈ ({u,v} : Finset V)) hv
  right
  intro a ha
  rcases Multiset.mem_add.mp (hc a ha) with he|he
  · rw [mem_val] at he
    exact (separate he (Disjoint.mono_left (mem_powersetCard.mp ha).1 hd)).elim
  · exact he

variable [Fintype V]

theorem payment_eq_cost (c : V → Fin 3) (x : Graph V) :
    payment c (x.map key) = cost 3 x c := by
  induction x using Multiset.induction_on with
  | empty => simp [payment,cost]
  | cons e x ih =>
    rw [Multiset.map_cons,payment,Multiset.filter_cons,Multiset.card_add,cost_cons,← ih]
    simp [payment,key,mono_pair]
    split <;> simp

def copies (z : Word V) : Finset (Finset V) :=
  (univ.powersetCard 4).filter (fun S => completeOn S z)

/-- Simplicity, a multiplicity bound, and a lower bound on the defect. -/
def certified (j : ℕ) (z : Word V) : Prop :=
  z.Nodup ∧ (copies z).card ≤ j ∧ ∀ c : V → Fin 3, j ≤ payment c z

def prize (j : ℕ) (z : Word V) : ℝ := if certified j z then 1 else 0

theorem prize_nn (j : ℕ) (z : Word V) : 0 ≤ prize j z := by
  unfold prize
  split <;> norm_num

theorem plant_certificate (hs : S.card = 4) (hx : ∀ a ∈ z, Disjoint a S)
    (h : certified j z) : certified (j+1) ((S.powersetCard 2).val + z) := by
  obtain ⟨hd,hcount,hpay⟩ := h
  refine ⟨?_,?_,?_⟩
  · refine Multiset.nodup_add.mpr ⟨Finset.nodup _,hd,Multiset.disjoint_left.mpr ?_⟩
    intro a he he'
    rw [mem_val] at he
    exact separate he (hx a he')
  · have hsub : copies ((S.powersetCard 2).val + z) ⊆ insert S (copies z) := by
      intro T ht
      obtain ⟨hm,hc⟩ := mem_filter.mp ht
      rcases only_new_copy hs (mem_powersetCard.mp hm).2 hx hc with e|e
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_filter.mpr ⟨hm,e⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hcount))
  · intro c
    rw [payment,Multiset.filter_add,Multiset.card_add,add_comm]
    exact Nat.add_le_add (payment_clique hs c) (hpay c)

theorem base_certificate {x : Graph V} (hd : (x.map key).Nodup) (hc : opt 3 x ≤ 0) :
    certified 0 (x.map key) := by
  have h : copies (x.map key) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨hm,he⟩ := mem_filter.mp hs
    exact (clique_failure (p:=3) (mem_powersetCard.mp hm).2 he).not_ge hc
  exact ⟨hd,by simp [h],fun _ => Nat.zero_le _⟩

theorem certifies_cost {x : Graph V} (h : certified j (x.map key)) : j ≤ opt 3 x := by
  obtain ⟨c,hc⟩ := exists_opt 3 x
  exact (h.2.2 c).trans_eq ((payment_eq_cost c x).trans hc)

end SparseColours.Tetra
