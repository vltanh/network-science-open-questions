module

public import CliqueSubdivisions.AttachVertex
public import CliqueSubdivisions.CyclicBase
public import CliqueSubdivisions.ForestClean

@[expose] public section

namespace CliqueSubdivisions.Contact

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Cyclic Simplicity

variable {n D : ℕ} {S : EdgeSet n} {A : Finset (Fin n)} {x v : Fin n}

/-- Old vertices in a fixed cluster that belong to the enlarged core. -/
def block (S : EdgeSet n) (A : Finset (Fin n)) (v : Fin n) :=
  (cluster S v).filter fun x => x.castSucc ∈ core (host (attachVertex S A))

lemma mem_block :
    x ∈ block S A v ↔ x ∈ cluster S v ∧ x.castSucc ∈ core (host (attachVertex S A)) :=
  mem_filter

/-- The exterior graph has a removable vertex in every nonempty induced subgraph. -/
lemma exterior_clean (S : EdgeSet n) :
    Forest.clean univ ∅ (outside (verts S) S) := by
  refine ⟨fun _ _ => subset_univ _,?_⟩
  intro B _ hB
  by_contra! h
  simp only [Forest.load,notMem_empty,ite_false,add_zero] at h
  have ht : Thick (host (outside (verts S) S)) B := fun x hx => h x hx
  have hs := (subset_core ht).trans (core_mono (outside_le S))
  obtain ⟨x,hx⟩ := hB
  obtain ⟨y,hy⟩ := card_pos.mp (lt_trans zero_lt_one (h x hx))
  exact outside_root (mem_filter.mp hy).2 (hs hx) (hs (mem_filter.mp hy).1)

private lemma degree_le (hx : x ∈ block S A v) :
    (nbr (host (attachVertex S A)) (core (host (attachVertex S A))) x.castSucc).card ≤
      (nbr (host (outside (verts S) S)) (block S A v) x).card +
      (if x ∈ core (host S) then (nbr (host S) (core (host S)) x).card else 0) +
      if x ∈ A then 1 else 0 := by
  let X := (nbr (host (outside (verts S) S)) (block S A v) x).image Fin.castSucc
  let Y := if x ∈ core (host S) then (nbr (host S) (core (host S)) x).image Fin.castSucc else ∅
  let Z : Finset (Fin (n+1)) := if x ∈ A then {Fin.last n} else ∅
  have hX : X.card = (nbr (host (outside (verts S) S)) (block S A v) x).card :=
    card_image_of_injective _ (Fin.castSucc_injective n)
  have hY : Y.card = if x ∈ core (host S)
      then (nbr (host S) (core (host S)) x).card else 0 := by
    unfold Y
    split
    · exact card_image_of_injective _ (Fin.castSucc_injective n)
    · rfl
  have hZ : Z.card = if x ∈ A then 1 else 0 := by unfold Z; split <;> simp
  rw [← hX,← hY,← hZ]
  apply le_trans _ ((card_union_le (X ∪ Y) Z).trans
    (Nat.add_le_add_right (card_union_le X Y) _))
  apply card_le_card
  intro y hy
  obtain ⟨hy,hxy⟩ := mem_filter.mp hy
  induction y using Fin.lastCases with
  | last =>
    have ha := (attach_last S A x).mp hxy.symm
    exact mem_union_right _ (by simp [Z,ha])
  | cast y =>
    have ha := (attach_old S A x y).mp hxy
    apply mem_union_left
    by_cases hh : (host (outside (verts S) S)).Adj x y
    · have hh' := (mem_cluster.mp (mem_block.mp hx).1).trans hh.reachable
      have hb : y ∈ block S A v := mem_block.mpr ⟨mem_cluster.mpr hh',hy⟩
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hb,hh⟩))
    have hc : x ∈ core (host S) := by_contra fun hn => hh (outside_adj ha hn)
    have hd : y ∈ core (host S) := by_contra fun hn => hh (outside_adj ha.symm hn).symm
    apply mem_union_right
    rw [show Y = _ from ite_eq_left hc]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hd,ha⟩)

/-- Charge exterior neighbours and a contact at most once. A core root contributes
its minimum internal degree. -/
def charge (S : EdgeSet n) (A : Finset (Fin n)) (v x : Fin n) :=
  (nbr (host (outside (verts S) S)) (block S A v) x).card +
    (if x ∈ A then 1 else 0) + 2 * (if x ∈ core (host S) then 1 else 0)

lemma charge_lower (hx : x ∈ block S A v) : 2 ≤ charge S A v x := by
  by_cases hc : x ∈ core (host S)
  · simp [charge,hc]
  have he := (core_thick _ _ (mem_block.mp hx).2).trans (degree_le hx)
  simpa [charge,hc] using he

lemma charge_sum (hb : (block S A v).Nonempty) :
    (∑ x ∈ block S A v, charge S A v x) + 2 ≤
      2*(block S A v).card + (block S A v ∩ A).card +
        2*(block S A v ∩ core (host S)).card := by
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole]
  simp only [Nat.cast_id,filter_mem_eq_inter]
  have h := Forest.forest_degree (exterior_clean S) (subset_univ _) hb
  omega

lemma root_count (S : EdgeSet n) (A : Finset (Fin n)) (v : Fin n) :
    (block S A v ∩ core (host S)).card ≤ 1 := by
  apply le_trans _ (card_le_one.mpr (uniq_core S v))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hc⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨(mem_block.mp hx).1,hc⟩

lemma mark_count (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → j ∉ cluster S i) (v : Fin n) :
    (block S A v ∩ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  by_contra hn
  apply hd i hi' j hj' hn
  rw [cluster_eq (mem_block.mp hi).1]
  exact (mem_block.mp hj).1

lemma charge_upper (hx : x ∈ block S A v) :
    charge S A v x ≤ 2 + (block S A v ∩ A).card := by
  have h : (∑ _y ∈ (block S A v).erase x, 2) ≤
      ∑ y ∈ (block S A v).erase x, charge S A v y :=
    sum_le_sum fun _ hy => charge_lower (mem_of_mem_erase hy)
  have he := charge_sum (show (block S A v).Nonempty from ⟨x,hx⟩)
  rw [← sum_erase_add _ _ hx] at he
  rw [sum_const,smul_eq_mul] at h
  have := root_count S A v
  have := card_erase_add_one hx
  omega

lemma active_cyclic (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → j ∉ cluster S i)
    (hx : x.castSucc ∈ core (host (attachVertex S A))) : x ∈ cyc S := by
  have hh : x ∈ block S A x := mem_block.mpr ⟨self_cluster S x,hx⟩
  have he := charge_sum (show (block S A x).Nonempty from ⟨x,hh⟩)
  have h : (∑ _y ∈ block S A x, 2) ≤ ∑ y ∈ block S A x, charge S A x y :=
    sum_le_sum fun _ hy => charge_lower hy
  rw [sum_const,smul_eq_mul] at h
  have := mark_count hd x
  have hc : 0 < (block S A x ∩ core (host S)).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hc
  obtain ⟨hi,hc⟩ := mem_inter.mp hi
  exact (cyc_iff S x).mpr ⟨i,hc,(mem_block.mp hi).1⟩

lemma qualified_old (hD : 4 ≤ D) (ha : ∀ i ∈ A, i ∉ badContact S)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → j ∉ cluster S i)
    (hx : x.castSucc ∈ qualified (host (attachVertex S A)) D) :
    x ∈ qualified (host S) D := by
  obtain ⟨hx,hq⟩ := mem_filter.mp hx
  have hb : x ∈ block S A x := mem_block.mpr ⟨self_cluster S x,hx⟩
  have hu := charge_upper hb
  unfold charge at hu
  have he := hq.trans (degree_le hb)
  have hm := mark_count hd x
  by_cases hc : x ∈ core (host S)
  · rw [ite_eq_left hc] at he hu
    apply mem_filter.mpr
    refine ⟨hc,?_⟩
    by_cases hz : (block S A x ∩ A).card = 0
    · omega
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    have hk : 3 ≤ (nbr (host S) (core (host S)) x).card := by omega
    apply (ha i hi').elim
    refine mem_filter.mpr ⟨mem_univ _,x,mem_filter.mpr ⟨hc,hk⟩,?_⟩
    rw [cluster_eq (mem_block.mp hi).1]
    exact self_cluster S x
  rw [ite_eq_right hc] at he hu
  omega

lemma last_upper (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → j ∉ cluster S i) :
    (nbr (host (attachVertex S A)) (core (host (attachVertex S A))) (Fin.last n)).card ≤
      (A ∩ cyc S).card := by
  rw [← card_image_of_injective _ (Fin.castSucc_injective n)]
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  induction x using Fin.lastCases with
  | last => exact (he.ne rfl).elim
  | cast i =>
    exact mem_image_of_mem _ (mem_inter.mpr ⟨(attach_last S A i).mp he,active_cyclic hd hx⟩)

end

end CliqueSubdivisions.Contact
