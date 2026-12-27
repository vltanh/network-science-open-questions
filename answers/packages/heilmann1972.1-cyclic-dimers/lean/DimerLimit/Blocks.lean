module

public import DimerLimit.Cuts

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

variable {x : Finset V → ℝ} {L W : Finset V} {r : ℝ} {k : ℕ}

def OddAt (W : Finset V) (S : Finset V) : Prop := S ⊆ W ∧ #S % 2 = 1

def Minimum (W : Finset V) (f : Finset V → ℝ) (r : ℝ) (k : ℕ) :=
  ∀ S, OddAt W S → r ≤ f S ∧ (f S = r → k ≤ #S)

noncomputable def blocks (W : Finset V) (f : Finset V → ℝ) (r : ℝ) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact W.powerset.filter fun S => #S % 2 = 1 ∧ f S = r ∧ #S = k

section
omit [DecidableEq V]
variable {f : Finset V → ℝ}

@[simp] theorem mem_blocks :
    S ∈ blocks W f r k ↔ OddAt W S ∧ f S = r ∧ #S = k := by
  simp [blocks,OddAt,and_assoc]

theorem min_blocks (s : OddAt W S) (bad : f S < 1) :
    ∃ r k, r < 1 ∧ Minimum W f r k ∧ (blocks W f r k).Nonempty := by
  classical
  let A := W.powerset.filter fun L => #L % 2 = 1
  have spec (L) : L ∈ A ↔ OddAt W L := by simp [A,OddAt]
  obtain ⟨T,ht,m⟩ := exists_min_image A f ⟨S,(spec _).mpr s⟩
  obtain ⟨U,hu,n⟩ := exists_min_image (A.filter (fun Z => f Z = f T)) card
    ⟨T,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨a,c⟩ := mem_filter.mp hu
  refine ⟨f T,#U,(m S ((spec _).mpr s)).trans_lt bad,?_,
    U,mem_blocks.mpr ⟨(spec _).mp a,c,rfl⟩⟩
  intro Z h
  have z := (spec _).mpr h
  exact ⟨m Z z,fun e => n Z (mem_filter.mpr ⟨z,e⟩)⟩

theorem min_size (m : Minimum W f r k) (a : OddAt W S) (c : OddAt W L)
    (sum : f S + f L ≤ r + r) : k ≤ #S := by
  obtain ⟨b,d⟩ := m _ a
  have h := (m _ c).1
  exact d (by linarith)

end

/-- Among odd sets of smallest deficiency, all sets of minimum size
are pairwise disjoint. -/
theorem disjoint_blocks (g : Pairs G) (hx : ∀ e ∈ G, 0 ≤ x e) (hs : ∀ v, 0 ≤ slack G x v)
    (m : Minimum W (defect G x) r k)
    (a : S ∈ blocks W (defect G x) r k) (c : L ∈ blocks W (defect G x) r k)
    (ne : S ≠ L) : Disjoint S L := by
  obtain ⟨⟨s,i⟩,u,z⟩ := mem_blocks.mp a
  obtain ⟨⟨t,j⟩,v,y⟩ := mem_blocks.mp c
  have p := card_union_add_card_inter S L
  by_cases o : #(S ∩ L) % 2 = 1
  · have h := defect_submodular g hx S L
    rw [u,v,add_comm] at h
    have w := min_size m (S := S ∩ L) (L := S ∪ L)
      ⟨inter_subset_left.trans s,o⟩ ⟨union_subset s t,by omega⟩ h
    have es := eq_of_subset_of_card_le inter_subset_left (z.le.trans w)
    have el := eq_of_subset_of_card_le inter_subset_right (y.le.trans w)
    exact (ne (es.symm.trans el)).elim
  · have d := card_sdiff_add_card_inter S L
    have d' := card_sdiff_add_card_inter L S
    rw [inter_comm L S] at d'
    have h := defect_posimodular g hx hs S L
    rw [u,v] at h
    have w := min_size m (S := S \ L) (L := L \ S)
      ⟨sdiff_subset.trans s,by omega⟩ ⟨sdiff_subset.trans t,by omega⟩ h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

end DimerLimit
