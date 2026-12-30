module

public import MayerRatios.Relabel

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι κ : Type}

/-- Add a leaf at a specified parent. The new label is none. -/
def attach (t : Tree ι) (p : Option ι) : Tree (Option ι) where
  parent v := (v.elim p t.parent).map some
  depth v := v.elim (t.level p + 1) t.depth
  step := by
    intro i
    cases i with
    | none => cases p <;> rfl
    | some i => simp only [Option.elim_some]; rw [t.step i]; cases t.parent i <;> rfl

@[simp] lemma attach_old (t : Tree ι) (p : Option ι) (i : ι) :
    (t.attach p).parent (some i) = (t.parent i).map some := rfl

@[simp] lemma attach_new (t : Tree ι) (p : Option ι) :
    (t.attach p).parent none = p.map some := rfl

@[simp] lemma height_old (t : Tree ι) (p : Option ι) (i : ι) :
    (t.attach p).depth (some i) = t.depth i := rfl

@[simp] lemma height_new (t : Tree ι) (p : Option ι) :
    (t.attach p).depth none = t.level p + 1 := rfl

@[simp] lemma lift_level (t : Tree ι) (p i : Option ι) :
    (t.attach p).level (i.map some) = t.level i := by cases i <;> rfl

lemma attach_inj {t t' : Tree ι} {p p' : Option ι} (h : t.attach p = t'.attach p') :
    t = t' ∧ p = p' := by
  have a := congrArg parent h
  exact ⟨parent_injective (funext fun i =>
    Option.map_injective (Option.some_injective _) (congrFun a (some i))),
    Option.map_injective (Option.some_injective _) (congrFun a none)⟩

variable [Fintype ι] [Fintype κ]

def leaves (t : Tree ι) : Finset ι :=
  univ.filter fun i => ∀ j, t.parent j ≠ some i

lemma mem_leaves (t : Tree ι) (i : ι) :
    i ∈ t.leaves ↔ ∀ j, t.parent j ≠ some i := by simp [leaves]

@[simp] lemma leaves_relabel (e : ι ≃ κ) (t : Tree ι) (i : ι) :
    e i ∈ (relabel e t).leaves ↔ i ∈ t.leaves := by
  rw [mem_leaves, mem_leaves,← e.forall_congr_right]
  simp only [parent_relabel]
  apply forall_congr'
  intro j
  cases t.parent j <;> simp

@[simp] lemma card_relabel (e : ι ≃ κ) (t : Tree ι) :
    #(relabel e t).leaves = #t.leaves := by
  have a : t.leaves.map e.toEmbedding = (relabel e t).leaves := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [leaves_relabel]
    simp
  rw [← a,card_map]

@[simp] lemma new_leaf (t : Tree ι) (p : Option ι) : none ∈ (t.attach p).leaves := by
  rw [mem_leaves]
  rintro (_ | j)
  · cases p <;> simp
  · rw [attach_old]; cases t.parent j <;> simp

lemma old_leaf (t : Tree ι) (p : Option ι) (i : ι) :
    some i ∈ (t.attach p).leaves ↔ p ≠ some i ∧ i ∈ t.leaves := by
  rw [mem_leaves,mem_leaves]
  have h (v : Option ι) : v.map some ≠ some (some i) ↔ v ≠ some i := by cases v <;> simp
  constructor
  · intro q
    exact ⟨(h p).mp (q none),fun j => (h _).mp (q (some j))⟩
  · rintro ⟨a,b⟩ (_ | j)
    · exact (h _).mpr a
    · exact (h _).mpr (b j)

lemma leaf_change (t : Tree ι) (p : Option ι) :
    #t.leaves ≤ #(t.attach p).leaves ∧ #(t.attach p).leaves ≤ #t.leaves + 1 := by
  let L := t.leaves.image some
  have c : #L = #t.leaves := card_image_of_injective _ (Option.some_injective _)
  have e : (t.attach p).leaves = insert none (L.erase p) := by
    ext i
    cases i with
    | none => simp
    | some i => simp [old_leaf,L,ne_comm]
  rw [e,card_insert_of_notMem (by simp [L])]
  by_cases b : p ∈ L
  · rw [card_erase_of_mem b];omega
  · rw [erase_eq_of_notMem b];omega

lemma exists_attach (u : Tree (Option ι)) (h : none ∈ u.leaves) :
    ∃ t p, attach (ι := ι) t p = u := by
  have a (i : Option ι) : (u.parent i).join.map some = u.parent i := by
    have hh := (mem_leaves _ _).mp h i
    cases v : u.parent i with
    | none => rfl
    | some p => cases p with
      | none => exact (hh v).elim
      | some _ => rfl
  let t : Tree ι := {
    parent := fun i => (u.parent (some i)).join
    depth := fun i => u.depth (some i)
    step := by
      intro i
      rw [u.step]
      have b := a (some i)
      cases v : u.parent (some i) with
      | none => rfl
      | some p => cases p with
        | none => simp [v] at b
        | some _ => rfl }
  refine ⟨t,(u.parent none).join,parent_injective ?_⟩
  funext i
  cases i with
  | none => exact a none
  | some i => exact a (some i)

end
end MayerRatios.Tree
