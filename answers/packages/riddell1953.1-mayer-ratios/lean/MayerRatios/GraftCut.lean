module

public import MayerRatios.GraftTree

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

variable {t : Tree ι} {v : Option ι} {U W : Finset ι}

/-- Strict descendants of v. -/
inductive Below (t : Tree ι) (v : Option ι) : ι → Prop where
  | first {i : ι} : t.parent i = v → Below t v i
  | next {i j : ι} : Below t v i → t.parent j = some i → Below t v j

lemma Below.lt {i : ι} (h : Below t v i) : t.level v < t.depth i := by
  induction h with
  | first h => rw [level_step,h]; omega
  | next _ h ih => rw [level_step,h,level_some]; omega

lemma below_root (t : Tree ι) (i : ι) : Below t none i := by
  generalize hn : t.depth i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have hh := t.level_step i
    cases hp : t.parent i with
    | none => exact .first hp
    | some j =>
      rw [hp,level_some] at hh
      exact .next (ih _ (by omega : t.depth j < n) j rfl) hp

/-- A union of branches at v. The parent of each selected label lies in
the set or equals v, and every child of a selected vertex is selected. -/
structure Cut (t : Tree ι) (v : Option ι) (U : Finset ι) : Prop where
  lower : ∀ i ∈ U, t.level v < t.depth i
  parent : ∀ i ∈ U, t.parent i = v ∨ ∃ j ∈ U, t.parent i = some j
  child : ∀ i ∈ U, ∀ j, t.parent j = some i → j ∈ U

lemma Cut.union (h : Cut t v U) (h' : Cut t v W) : Cut t v (U ∪ W) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi j hj => ?_⟩
  · exact (mem_union.mp hi).elim (h.lower i) (h'.lower i)
  · rcases mem_union.mp hi with hi|hi
    · rcases h.parent i hi with he|⟨k,hk,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k,mem_union_left _ hk,he⟩
    · rcases h'.parent i hi with he|⟨k,hk,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k,mem_union_right _ hk,he⟩
  · rcases mem_union.mp hi with hi|hi
    · exact mem_union_left _ (h.child i hi j hj)
    · exact mem_union_right _ (h'.child i hi j hj)

lemma Cut.unselected (h : Cut t v U) {j : ι} (hv : v = some j) : j ∉ U := by
  intro hj
  have h' := h.lower j hj
  rw [hv,level_some] at h'
  exact h'.false

def inside (U : Finset ι) : Option ι → Option (Branch U)
  | none => none
  | some i => if h : i ∈ U then some ⟨i,h⟩ else none

def outside (U : Finset ι) : Option ι → Option (Trunk U)
  | none => none
  | some i => if h : i ∈ U then none else some ⟨i,h⟩

lemma Cut.inside_root (h : Cut t v U) : inside U v = none := by
  cases v with
  | none => rfl
  | some j => simp [inside,h.unselected rfl]

lemma Cut.outside_root (h : Cut t v U) : (outside U v).map Subtype.val = v := by
  cases v with
  | none => rfl
  | some j => simp [outside,h.unselected rfl]

lemma Cut.outside_parent (h : Cut t v U) (i : Trunk U) :
    (outside U (t.parent i.val)).map Subtype.val = t.parent i.val := by
  cases hp : t.parent i.val with
  | none => rfl
  | some j =>
    have hj : j ∉ U := fun hj => i.property (h.child _ hj _ hp)
    simp [outside,hj]

def Cut.branch (h : Cut t v U) : Tree (Branch U) where
  parent i := inside U (t.parent i.val)
  depth i := t.depth i.val - t.level v
  step i := by
    rw [level_step]
    rcases h.parent _ i.property with hp|⟨j,hj,hp⟩
    · rw [hp,h.inside_root]
      simp
    · rw [hp,level_some,inside,dite_eq_left hj,Option.elim_some]
      have hh := h.lower j hj
      dsimp only
      omega

def Cut.trunk (h : Cut t v U) : Tree (Trunk U) where
  parent i := outside U (t.parent i.val)
  depth i := t.depth i.val
  step i := by
    rw [level_step]
    conv_lhs => enter [1,2]; rw [←h.outside_parent i]
    cases outside U (t.parent i.val) <;> rfl

lemma Cut.restore (h : Cut t v U) : glue U h.branch h.trunk (outside U v) = t := by
  apply parent_injective
  funext i
  by_cases hi : i ∈ U
  · let j : Branch U := ⟨i,hi⟩
    rw [show i = j.val from rfl,parent_branch]
    change attach U _ (inside U (t.parent i)) = t.parent i
    rcases h.parent i hi with hp|⟨k,hk,hp⟩
    · rw [hp,h.inside_root,attach,h.outside_root]
    · rw [hp,inside,dite_eq_left hk,attach]
  · let j : Trunk U := ⟨i,hi⟩
    rw [show i = j.val from rfl,parent_trunk]
    exact h.outside_parent _

end
end MayerRatios.Graft
