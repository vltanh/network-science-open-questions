module

public import BranchOrder.Restricted

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


variable {X : Type} [TopologicalSpace X]

/-- Enumerate a countable subfamily with the same union.
The empty set pads a finite or empty family. -/
theorem enumerate_opens [SecondCountableTopology X] (S : Set (Set X)) (empty : ∅ ∈ S)
    (op : ∀ V ∈ S, IsOpen V) : ∃ V : ℕ → Set X, (∀ i, V i ∈ S) ∧ ⋃ i, V i = ⋃₀ S := by
  obtain ⟨T, ct, sub, eq⟩ := TopologicalSpace.isOpen_sUnion_countable S op
  obtain ⟨V, v⟩ := (ct.insert (∅ : Set X)).exists_eq_range ⟨_, mem_insert _ _⟩
  refine ⟨V, ?_, ?_⟩
  · intro i
    have h : V i ∈ insert (∅ : Set X) T := v.symm ▸ mem_range_self i
    exact insert_subset empty sub h
  · rw [← sUnion_range, ← v, sUnion_insert, empty_union, eq]

/-- Assign overlaps by first occurrence, giving W priority at a tie. -/
def firstOpen (V W : ℕ → Set X) : Set X :=
  ⋃ i, V i \ ⋃ j ∈ Iic i, closure (W j)

theorem open_first {V : ℕ → Set X} (op : ∀ i, IsOpen (V i)) (W : ℕ → Set X) :
    IsOpen (firstOpen V W) :=
  isOpen_iUnion fun i => (op i).sdiff ((finite_Iic i).isClosed_biUnion (fun _ _ => isClosed_closure))

/-- Each side avoids the frontier of the other side at every stage.
The two resulting open parts therefore cover the union. -/
theorem priority {V W : ℕ → Set X} (vo : ∀ i, IsOpen (V i)) (wo : ∀ i, IsOpen (W i))
    (vw : ∀ i j, V i ∩ closure (W j) ⊆ W j)
    (wv : ∀ i j, W i ∩ closure (V j) ⊆ V j)
    {x : X} (hx : x ∈ frontier (firstOpen V W)) (h : ∃ i, x ∈ V i ∨ x ∈ W i) : False := by
  let n := Nat.find h
  have at_n : x ∈ V n ∨ x ∈ W n := Nat.find_spec h
  have earlier : ∀ j < n, ¬ (x ∈ V j ∨ x ∈ W j) := fun _ e => Nat.find_min h e
  by_cases xw : x ∈ W n
  · let E := W n \ ⋃ j ∈ Iio n, closure (V j)
    have op : IsOpen E :=
      (wo n).sdiff ((finite_Iio n).isClosed_biUnion (fun _ _ => isClosed_closure))
    have mem : x ∈ E := by
      refine ⟨xw, ?_⟩
      intro out
      obtain ⟨j, lt, cl⟩ := mem_iUnion₂.mp out
      exact earlier j lt (Or.inl (wv n j ⟨xw, cl⟩))
    obtain ⟨y, ⟨yw, miss⟩, yd⟩ := mem_closure_iff.mp hx.1 E op mem
    obtain ⟨i, yv, no⟩ := mem_iUnion.mp yd
    rcases lt_or_ge i n with lt | ge
    · exact miss (mem_iUnion₂.mpr ⟨i, lt, subset_closure yv⟩)
    · exact no (mem_iUnion₂.mpr ⟨n, ge, subset_closure yw⟩)
  · have xv := at_n.resolve_right xw
    rw [(open_first vo W).frontier_eq] at hx
    apply hx.2
    refine mem_iUnion.mpr ⟨n, xv, ?_⟩
    intro out
    obtain ⟨j, le, cl⟩ := mem_iUnion₂.mp out
    have w := vw n j ⟨xv, cl⟩
    rcases lt_or_eq_of_le (mem_Iic.mp le) with lt | eq
    · exact earlier j lt (Or.inr w)
    · exact xw (eq ▸ w)

end BranchOrder
