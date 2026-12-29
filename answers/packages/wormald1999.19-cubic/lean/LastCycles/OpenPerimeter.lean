module

public import LastCycles.Capacity

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

lemma Strand.edge_repr {A : Type} {p : Strand A} {e : A × A} (he : e ∈ p.edges) :
    ∃ i, i < p.len ∧ p.step i = e := by
  obtain ⟨i,hi,h⟩ := mem_image.mp he
  exact ⟨i,mem_range.mp hi,h⟩

lemma Strand.forest {A : Type} {p : Strand A} (h : 0 < p.len) :
    Forest p.edges (catalan p.len) 1 := by
  have hh := Forest.empty.attach p h (by simp [ends])
  simpa using hh

open scoped Fin.CommRing

variable {l : ℕ} [NeZero l]

def opened (u : Fin l) : Strand (Fin l) where
  len := l-1
  label j := u + 1 + (j : Fin l)
  inj i hi j hj h := by
    have ht := congrArg Fin.val (add_left_cancel h)
    have hh : 0 < l := NeZero.pos l
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht
    exact ht

lemma opened_step (u : Fin l) (i : ℕ) :
    (opened u).step i =
      ((opened u).label i,finRotate l ((opened u).label i)) := by
  simp [Strand.step,opened,finRotate_apply,add_assoc]

lemma opened_skip (u : Fin l) (i : ℕ) (hi : i < l-1) : (opened u).label i ≠ u := by
  intro h
  change u + 1 + (i : Fin l) = u at h
  have he : ((i+1 : ℕ) : Fin l) = 0 := by
    apply add_left_cancel (a:=u)
    rw [Nat.cast_add,Nat.cast_one,add_comm (i:Fin l),← add_assoc,add_zero]
    exact h
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Fin.natCast_eq_zero.mp he)

lemma opened_eq (u : Fin l) :
    (opened u).edges = (perimeter l).erase (u,finRotate l u) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Strand.edge_repr he
    rw [opened_step]
    exact mem_erase.mpr ⟨fun h => opened_skip u i hi (congrArg Prod.fst h),
      mem_image_of_mem _ (mem_univ _)⟩
  have hp : (u,finRotate l u) ∈ perimeter l := mem_image_of_mem _ (mem_univ u)
  rw [card_erase_of_mem hp,perimeter_size,
    Strand.edge_count]
  exact le_rfl

omit [NeZero l] in
lemma opened_forest (hl : 3 ≤ l) {e : Fin l × Fin l} (he : e ∈ perimeter l) :
    Forest ((perimeter l).erase e) (catalan (l-1)) 1 := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨u,_,rfl⟩ := mem_image.mp he
  rw [← opened_eq]
  exact Strand.forest (p:=opened u) (show 0 < l-1 by omega)

end LastCycles
