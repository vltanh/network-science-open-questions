module

public import LastCycles.Strand

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}

namespace Strand

variable {p : Strand A}

def left (p : Strand A) (hi : i < p.len) : Strand A where
  len := i
  label := p.label
  inj j hj k hk h := p.inj j (by omega) k (by omega) h

def right (p : Strand A) (hi : i < p.len) : Strand A where
  len := p.len-1-i
  label j := p.label (j+(i+1))
  inj j hj k hk h := Nat.add_right_cancel (p.inj _ (by omega) _ (by omega) h)

lemma left_labels (hi : i < p.len) : (p.left hi).labels ⊆ p.labels := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have hh : j < i+1 := mem_range.mp hj
  exact mem_image_of_mem _ (mem_range.mpr (show j < p.len+1 by omega))

lemma right_labels (hi : i < p.len) : (p.right hi).labels ⊆ p.labels := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have hh : j < p.len-1-i+1 := mem_range.mp hj
  exact mem_image_of_mem _ (mem_range.mpr (show j+(i+1) < p.len+1 by omega))

lemma cut_apart (hi : i < p.len) :
    Disjoint (p.left hi).labels (p.right hi).labels := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨k,hk,he⟩ := mem_image.mp hw
  have hj' : j < i+1 := mem_range.mp hj
  have hk' : k < p.len-1-i+1 := mem_range.mp hk
  have hh := p.inj (k+(i+1)) (by omega) j (by omega) he
  omega

lemma cut_edges (hi : i < p.len) :
    p.edges.erase (p.step i) = (p.left hi).edges ∪ (p.right hi).edges := by
  ext e
  constructor
  · intro h
    obtain ⟨hn,h⟩ := mem_erase.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have ht := mem_range.mp hj
    rcases lt_trichotomy j i with hl|rfl|hr
    · exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_range.mpr hl)))
    · exact (hn rfl).elim
    refine mem_union.mpr (.inr (mem_image.mpr ⟨j-(i+1),mem_range.mpr
      (show j-(i+1) < p.len-1-i by omega),?_⟩))
    change (p.label (j-(i+1)+(i+1)),p.label (j-(i+1)+1+(i+1))) = _
    rw [Nat.sub_add_cancel hr,show j-(i+1)+1+(i+1)=j+1 by omega]
    rfl
  intro h
  rcases mem_union.mp h with hl|hr
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    have hj' : j < i := mem_range.mp hj
    have ht := hj'.trans hi
    refine mem_erase.mpr ⟨?_,mem_image_of_mem p.step (mem_range.mpr ht)⟩
    exact fun h => hj'.ne (p.edge_inj (mem_range.mpr ht) (mem_range.mpr hi) h)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  have hj' : j < p.len-1-i := mem_range.mp hj
  have ht : j+(i+1) < p.len := by omega
  have he : (p.right hi).step j = p.step (j+(i+1)) := by
    change (p.label (j+(i+1)),p.label (j+1+(i+1))) = _
    rw [show j+1+(i+1)=j+(i+1)+1 by omega]
    rfl
  rw [he]
  refine mem_erase.mpr ⟨?_,mem_image_of_mem p.step (mem_range.mpr ht)⟩
  exact fun h => (show j+(i+1) ≠ i by omega)
    (p.edge_inj (mem_range.mpr ht) (mem_range.mpr hi) h)

end Strand

end LastCycles
