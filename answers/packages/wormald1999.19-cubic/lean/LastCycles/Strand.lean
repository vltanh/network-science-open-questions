module

public import LastCycles.Intensities
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}

/-- The vertices of an oriented edge set, omitting isolates. -/
def ends (E : Finset (A × A)) : Finset A := E.image Prod.fst ∪ E.image Prod.snd

lemma mem_ends : v ∈ ends E ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by
  simp only [ends,mem_union,mem_image]
  grind

lemma ends_mono (h : E ⊆ F) : ends E ⊆ ends F := by
  intro v hv
  obtain ⟨e,he,hh⟩ := mem_ends.mp hv
  exact mem_ends.mpr ⟨e,h he,hh⟩

lemma ends_union (E F : Finset (A × A)) : ends (E ∪ F) = ends E ∪ ends F := by
  ext v
  simp only [mem_ends,mem_union]
  grind

lemma ends_split (h : Disjoint (ends E) (ends F)) : Disjoint E F := by
  refine disjoint_left.mpr fun e he hf => disjoint_left.mp h
    ((mem_ends (v:=e.1)).mpr ⟨e,he,.inl rfl⟩) (mem_ends.mpr ⟨e,hf,.inl rfl⟩)

lemma load_zero (h : v ∉ ends E) : loadAt E v = 0 := by
  refine sum_eq_zero fun e he => ?_
  have hn : ¬ (v = e.1 ∨ v = e.2) := fun hv => h (mem_ends.mpr ⟨e,he,hv⟩)
  rw [ite_eq_right (not_or.mp hn).1,ite_eq_right (not_or.mp hn).2,zero_add]

lemma load_pos (h : v ∈ ends E) : 0 < loadAt E v := by
  obtain ⟨e,he,hh⟩ := mem_ends.mp h
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,he,?_⟩
  rcases hh with h|h
  · rw [ite_eq_left h]; omega
  rw [ite_eq_left h]; omega

lemma load_union (h : Disjoint (ends E) (ends F)) (v : A) :
    loadAt (E ∪ F) v = loadAt E v + loadAt F v := sum_union (ends_split h)

/-- A path with a single vertex when the edge count is zero. -/
structure Strand (A : Type) where
  len : ℕ
  label : ℕ → A
  inj : ∀ i, i ≤ len → ∀ j, j ≤ len → label i = label j → i = j

namespace Strand

variable {p : Strand A}

def step (p : Strand A) (i : ℕ) := (p.label i,p.label (i+1))

def edges (p : Strand A) := (range p.len).image p.step

def labels (p : Strand A) := (range (p.len+1)).image p.label

lemma edge_inj (p : Strand A) : Set.InjOn p.step ↑(range p.len) := by
  intro i hi j hj h
  exact p.inj i (mem_range.mp hi).le j (mem_range.mp hj).le (congrArg Prod.fst h)

lemma label_inj (p : Strand A) : Set.InjOn p.label ↑(range (p.len+1)) := by
  intro i hi j hj h
  exact p.inj i (Nat.le_of_lt_succ (mem_range.mp hi)) j
    (Nat.le_of_lt_succ (mem_range.mp hj)) h

lemma edge_count (p : Strand A) : #p.edges = p.len := by
  rw [edges,card_image_of_injOn p.edge_inj,card_range]

lemma label_count (p : Strand A) : #p.labels = p.len + 1 := by
  rw [labels,card_image_of_injOn p.label_inj,card_range]

lemma all_labels (p : Strand A) : ends p.edges ⊆ p.labels := by
  intro v hv
  obtain ⟨e,he,hh⟩ := mem_ends.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have ht := mem_range.mp hi
  rcases hh with hh|hh
  · exact mem_image.mpr ⟨i,mem_range.mpr (by omega),hh.symm⟩
  exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),hh.symm⟩

lemma used (hp : 0 < p.len) : ends p.edges = p.labels := by
  refine Subset.antisymm p.all_labels ?_
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have ht := mem_range.mp hi
  cases i with
  | zero => exact mem_ends.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr hp),.inl rfl⟩
  | succ i => exact mem_ends.mpr ⟨_,mem_image_of_mem _
      (mem_range.mpr (show i < p.len by omega)),.inr rfl⟩

end Strand

namespace Strand

lemma load_bound (p : Strand A) (v : A) : loadAt p.edges v ≤ 2 := by
  by_cases hv : v ∈ p.labels
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have hh : j ≤ p.len := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [loadAt,edges,sum_image p.edge_inj]
    refine le_trans (b:=∑ i ∈ range p.len,
      ((if i = j then (1:ℕ) else 0) + (if i = j-1 then 1 else 0))) (sum_le_sum ?_) ?_
    · intro i hi
      have ht := mem_range.mp hi
      apply Nat.add_le_add
      · split
        · rename_i h
          rw [ite_eq_left (p.inj j hh i ht.le h).symm]
        exact Nat.zero_le _
      split
      · rename_i h
        have he := p.inj j hh (i+1) ht h
        rw [ite_eq_left (by omega)]
      exact Nat.zero_le _
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
    split <;> split <;> omega
  rw [load_zero (fun h => hv (p.all_labels h))]
  omega

end Strand

end LastCycles
