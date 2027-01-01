module

public import CliqueSubdivisions.ArmsColor
public import CliqueSubdivisions.SimplicityMatching

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq V] {f : I → V}

lemma other {i : I} (hi : (fibre f (f i)).card = 2) :
    ∃ j, j ≠ i ∧ f j = f i ∧ ∀ k, f k = f i → k = i ∨ k = j := by
  classical
  have hc : ((fibre f (f i)).erase i).card = 1 := by
    rw [card_erase_of_mem (mem_fibre.mpr rfl),hi]
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  have hm : j ∈ (fibre f (f i)).erase i := by rw [hj]; simp
  obtain ⟨hne,he⟩ := mem_erase.mp hm
  refine ⟨j,hne,mem_fibre.mp he,fun k hk => ?_⟩
  by_cases hki : k = i
  · exact Or.inl hki
  have h : k ∈ (fibre f (f i)).erase i := mem_erase.mpr ⟨hki,mem_fibre.mpr hk⟩
  rw [hj] at h
  exact Or.inr (mem_singleton.mp h)

def through (f : I → V) (i : I) : I :=
  if h : (fibre f (f i)).card = 2 then (other h).choose else i

lemma through_eq (i : I) : through f i = i ↔ (fibre f (f i)).card ≠ 2 := by
  unfold through
  split
  · rename_i h
    exact iff_of_false (other h).choose_spec.1 (not_not.mpr h)
  exact iff_of_true rfl ‹_›

lemma through_same (i : I) : f (through f i) = f i := by
  unfold through
  split
  · rename_i h; exact (other h).choose_spec.2.1
  rfl

lemma through_other {i : I} (h : through f i ≠ i) (j : I) (he : f j = f i) :
    j = i ∨ j = through f i := by
  have hc : (fibre f (f i)).card = 2 := not_not.mp (mt (through_eq i).mpr h)
  rw [through,dite_eq_left hc]
  exact (other hc).choose_spec.2.2 j he

lemma through_seam (f : I → V) : Seam (through f) f := by
  refine ⟨?_,through_same,fun _ => through_other⟩
  intro i
  by_cases h : through f i = i
  · rw [h,h]
  have hv := through_other h (through f (through f i))
    ((through_same _).trans (through_same _))
  refine hv.resolve_right ?_
  intro he
  apply h
  apply (through_eq _).mpr
  have h' := (through_eq _).mp he
  rw [through_same (f := f) i] at h'
  exact h'

open Simplicity

variable {m : ℕ}

lemma law_shuffle (m : ℕ) : Law (mate (m := m)) univ univ := by
  refine ⟨fun _ _ _ _ => mem_univ _,fun π _ i _ => mate_ne π i,?_,
    fun π _ i _ => mate_mate π i⟩
  intro x _ y _
  refine ⟨Equiv.mulRight (Equiv.swap x y), fun _ => by simp, ?_⟩
  intro π i _
  change (Equiv.swap x y).symm (π.symm (turn (π (Equiv.swap x y (Equiv.swap x y i))))) = _
  rw [Equiv.swap_apply_self,Equiv.symm_swap]
  rfl

def branches (f : Slot m → V) := univ.filter fun i => (fibre f (f i)).card ≠ 2

lemma branch_iff (f : Slot m → V) (i : Slot m) : i ∈ branches f ↔ through f i = i := by
  simp [branches,through_eq]

def compressed (f : Slot m → V) (π : Shuffle m) := terminal (mate π) (through f)

lemma law_branches (f : Slot m → V) : Law (compressed f) univ (branches f) :=
  law_terminal (law_shuffle m) (fun π => mate_mate π) (through_seam f).back (branch_iff f)

end

end CliqueSubdivisions.Arms
