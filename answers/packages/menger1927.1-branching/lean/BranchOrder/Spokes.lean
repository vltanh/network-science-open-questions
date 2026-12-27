module

public import BranchOrder.Traces

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


variable {ι : Type} {F : ι → Type} (o : ∀ i, F i)

/-- Retraction onto the given coordinate. -/
def coord (i : ι) (x : Bouquet o) : F i := x.val i

/-- Inclusion of the given pointed space. -/
def spoke (i : ι) (y : F i) : Bouquet o :=
  ⟨update o i y, i, fun _ e => update_of_ne e y o⟩

@[simp] theorem coord_spoke (i : ι) (y : F i) : coord o i (spoke o i y) = y :=
  update_self i y o

theorem coord_other {i j : ι} (e : j ≠ i) (y : F i) : coord o j (spoke o i y) = o j :=
  update_of_ne e y o

theorem spoke_inverse (i : ι) : LeftInverse (coord o i) (spoke o i) :=
  coord_spoke o i

theorem on_spoke (x : Bouquet o) : ∃ i, spoke o i (coord o i x) = x := by
  obtain ⟨i, hi⟩ := x.2
  refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
  by_cases e : j = i
  · subst j
    exact coord_spoke o i _
  · exact (coord_other o e _).trans (hi j e).symm

theorem off_center {x : Bouquet o} {i : ι} (h : coord o i x ≠ o i) :
    spoke o i (coord o i x) = x := by
  obtain ⟨j, eq⟩ := on_spoke o x
  by_cases e : i = j
  · subst i
    exact eq
  · exact (h ((congrArg (coord o i) eq).symm.trans (coord_other o e _))).elim

section
variable [∀ i, TopologicalSpace (F i)]

theorem continuous_coord (i : ι) : Continuous (coord o i) :=
  (continuous_apply i).comp continuous_subtypeVal

theorem continuous_spoke (i : ι) : Continuous (spoke o i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases e : j = i
  · subst j
    simp only [update_self]
    exact continuous_id
  · simp only [update_of_ne e]
    exact continuous_const

theorem closed_spoke [∀ i, T2Space (F i)] (i : ι) : IsClosedEmbedding (spoke o i) :=
  (spoke_inverse o i).isClosedEmbedding (continuous_coord o i) (continuous_spoke o i)

end

variable [Nonempty ι]

@[simp] theorem spoke_base (i : ι) : spoke o i (o i) = vertex o := by
  apply Subtype.ext
  exact update_eq_self i o

theorem some_coord {x : Bouquet o} (h : x ≠ vertex o) : ∃ i, coord o i x ≠ o i := by
  by_contra! e
  exact h (Subtype.ext (funext e))

variable [∀ i, TopologicalSpace (F i)]

theorem connected_bouquet [∀ i, ConnectedSpace (F i)] : ConnectedSpace (Bouquet o) := by
  refine connectedSpace_iff_univ.mpr ⟨⟨vertex o, mem_univ _⟩,
    isPreconnected_of_forall (vertex o) ?_⟩
  intro x _
  obtain ⟨i, eq⟩ := on_spoke o x
  exact ⟨range (spoke o i), subset_univ _, ⟨o i, spoke_base o i⟩,
    ⟨_, eq⟩, isPreconnected_range (continuous_spoke o i)⟩

end BranchOrder
