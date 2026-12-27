module

public import SafeSwitches.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}

omit [DecidableEq V] in
@[simp] theorem mem_nbr : x ∈ nbr W G u ↔ x ∈ W ∧ G u x := mem_filter

@[simp] theorem mem_only :
    x ∈ only W G u v ↔ x ∈ W ∧ x ≠ v ∧ G u x ∧ ¬G v x := by
  simp only [only, mem_sdiff, mem_erase, mem_nbr]
  tauto

@[simp] theorem mem_bd :
    x ∈ bd W G A ↔ x ∈ W ∧ x ∉ A ∧ ∃ a ∈ A, G a x := by
  simp only [bd, mem_filter, mem_sdiff, and_assoc]

theorem mem_far :
    x ∈ far W G A ↔ x ∈ W ∧ x ∉ A ∧ x ∉ bd W G A := by
  simp only [far, mem_sdiff, mem_union]
  tauto

theorem mem_far' :
    x ∈ far W G A ↔ x ∈ W ∧ x ∉ A ∧ ∀ a ∈ A, ¬G a x := by
  rw [mem_far, mem_bd]
  grind

theorem bd_sub : bd W G A ⊆ W := fun _ h => (mem_bd.mp h).1

theorem far_sub : far W G A ⊆ W := fun _ h => (mem_far.mp h).1

theorem bd_intro (hx : x ∈ W) (ha : x ∉ A) (hy : y ∈ A) (hg : G y x) :
    x ∈ bd W G A := mem_bd.mpr ⟨hx, ha, y, hy, hg⟩

theorem far_anti (hx : x ∈ A) (hy : y ∈ far W G A) : ¬G x y :=
  (mem_far'.mp hy).2.2 x hx

theorem union_bd_sub (ha : A ⊆ W) : A ∪ bd W G A ⊆ W :=
  union_subset ha bd_sub

theorem bd_disj : Disjoint A (bd W G A) :=
  disjoint_left.mpr fun _ h h' => (mem_bd.mp h').2.1 h

theorem bd_partition (ha : A ⊆ W) (G : Graph V) :
    (far W G A).card + (A.card + (bd W G A).card) = W.card := by
  rw [← card_union_of_disjoint bd_disj]
  exact card_sdiff_add_card_eq_card (union_bd_sub ha)

theorem nbr_bd (hs : Simple G) (x : V) (W : Finset V) :
    bd W G {x} = nbr W G x := by
  ext y
  simp only [mem_bd, mem_singleton, mem_nbr, exists_eq_left]
  grind [Simple]

theorem far_far (hs : Simple G) (ha : A ⊆ W) :
    A ⊆ far W G (far W G A) := by
  intro a h
  exact mem_far'.mpr ⟨ha h, fun u => (mem_far.mp u).2.1 h,
    fun b hb e => far_anti h hb (hs.1 b a e)⟩

theorem bd_far (hs : Simple G) : bd W G (far W G A) ⊆ bd W G A := by
  intro x hx
  obtain ⟨hw, h, a, ha, e⟩ := mem_bd.mp hx
  by_contra hb
  have hn : x ∉ A := fun xx => far_anti xx ha (hs.1 a x e)
  exact h (mem_far.mpr ⟨hw, hn, hb⟩)

theorem card_cross (hab : A ∪ B ⊆ F ∪ P) (hcd : A ∩ B ⊆ F ∩ P) :
    A.card + B.card ≤ F.card + P.card := by
  rw [← card_union_add_card_inter, ← card_union_add_card_inter F P]
  exact Nat.add_le_add (card_le_card hab) (card_le_card hcd)

theorem bd_submod (W : Finset V) (G : Graph V) (A B : Finset V) :
    (bd W G (A ∩ B)).card + (bd W G (A ∪ B)).card ≤
      (bd W G A).card + (bd W G B).card := by
  apply card_cross
  · intro x hx
    simp only [mem_union, mem_bd, mem_inter] at *
    grind
  · intro x hx
    simp only [mem_union, mem_bd, mem_inter] at *
    grind

theorem Strong.bound (h : Strong W k G) (ha : A ⊆ W) (hne : A.Nonempty)
    (hcard : k ≤ (W \ A).card) : k ≤ (bd W G A).card := by
  by_cases hz : (far W G A).Nonempty
  · exact h.2 A ha hne hz
  refine le_trans hcard (card_le_card ?_)
  intro x hx
  obtain ⟨hw, hx⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction fun hn => hz ⟨x, mem_far.mpr ⟨hw, hx, hn⟩⟩

theorem Strong.deg (h : Strong W k G) (hs : Simple G) (hx : x ∈ W) :
    k ≤ degree W G x := by
  have hw : ({x} : Finset V) ⊆ W := singleton_subset_iff.mpr hx
  unfold degree
  rw [← nbr_bd hs]
  apply h.bound hw (singleton_nonempty x)
  have e := card_sdiff_add_card_eq_card hw
  rw [card_singleton] at e
  have := h.1
  omega

theorem Strong.lower (h : Strong W k G) (h' : q ≤ k) : Strong W q G :=
  ⟨lt_of_le_of_lt h' h.1, fun a ha ne z => le_trans h' (h.2 a ha ne z)⟩

theorem Strong.mono (h : Strong W k G) (e : ∀ a b, G a b → H a b) :
    Strong W k H := by
  refine ⟨h.1, fun A ha hne hf => ?_⟩
  have sub : bd W G A ⊆ bd W H A := by
    intro x hx
    obtain ⟨hw, hn, a, ha, g⟩ := mem_bd.mp hx
    exact bd_intro hw hn ha (e _ _ g)
  have sub' : far W H A ⊆ far W G A := by
    intro x hx
    obtain ⟨hw, hn, hn'⟩ := mem_far.mp hx
    exact mem_far.mpr ⟨hw, hn, fun j => hn' (sub j)⟩
  exact le_trans (h.2 _ ha hne (hf.mono sub')) (card_le_card sub)

theorem bd_delete (W A : Finset V) (G : Graph V) (v : V) :
    bd W G A ⊆ insert v (bd (W.erase v) G A) := by
  intro a ha
  simp only [mem_bd, mem_insert, mem_erase] at *
  grind

theorem Strong.delete (h : Strong W (q+1) G) (hv : v ∈ W) :
    Strong (W.erase v) q G := by
  constructor
  · have := h.1
    have := card_erase_add_one hv
    omega
  intro A ha hn hf
  obtain ⟨x, hx⟩ := hf
  obtain ⟨hw, hv, he⟩ := mem_far'.mp hx
  have hf' : x ∈ far W G A := mem_far'.mpr ⟨mem_of_mem_erase hw, hv, he⟩
  have h1 := h.2 A (ha.trans (erase_subset _ _)) hn ⟨_, hf'⟩
  have h2 := card_le_card (bd_delete W A G v)
  have h3 := card_insert_le v (bd (W.erase v) G A)
  omega

end SafeSwitches
