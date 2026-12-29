module

public import LastCycles.Forest

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}

lemma strand_catalan (i : ℕ) (hi : 0 < i) :
    ∑ j ∈ range i, catalan j * catalan (i-1-j) = catalan i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.succ_sub_one,sum_range,catalan_succ]

namespace Strand

def ticket (p : Strand A) (e : A × A) :=
  ∑ i ∈ range p.len, if p.step i = e then catalan i * catalan (p.len-1-i) else 0

lemma ticket_at {p : Strand A} (hi : i < p.len) :
    p.ticket (p.step i) = catalan i * catalan (p.len-1-i) := by
  rw [ticket,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [ite_eq_left rfl]
  exact fun j hj he => ite_eq_right (fun h => he (p.edge_inj hj (mem_range.mpr hi) h))

lemma ticket_sum {p : Strand A} (hp : 0 < p.len) :
    ∑ e ∈ p.edges, p.ticket e = catalan p.len := by
  rw [edges,sum_image p.edge_inj,← strand_catalan p.len hp]
  exact sum_congr rfl fun i hi => ticket_at (mem_range.mp hi)

end Strand

lemma erase_first (h : e ∉ F) : (E ∪ F).erase e = E.erase e ∪ F := by
  ext
  simp only [mem_union,mem_erase]
  grind

lemma erase_second (h : e ∉ E) : (E ∪ F).erase e = E ∪ F.erase e := by
  rw [union_comm,erase_first h,union_comm]

lemma Forest.drops (h : Forest E a b) :
    ∃ g : A × A → ℕ, (∀ e ∈ E, ∃ b', Forest (E.erase e) (g e) b') ∧
      ∑ e ∈ E, g e = b*a := by
  induction h with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @attach E a b h p hp hd ih =>
    obtain ⟨g,hg,hs⟩ := ih
    let G (e : A × A) :=
      if e ∈ E then g e * catalan p.len else a * p.ticket e
    have hh := ends_split (hd.mono_right p.all_labels)
    have h₁ (e : A × A) (he : e ∈ E) : G e = g e * catalan p.len :=
      ite_eq_left he
    have h₂ (e : A × A) (he : e ∈ p.edges) : G e = a * p.ticket e :=
      ite_eq_right (disjoint_left.mp hh.symm he)
    refine ⟨G,?_,?_⟩
    · intro e he
      rcases mem_union.mp he with h'|h'
      · obtain ⟨b',hb⟩ := hg e h'
        rw [h₁ e h',erase_first (disjoint_left.mp hh h')]
        exact ⟨_,hb.attach p hp (hd.mono_left (ends_mono (erase_subset _ _)))⟩
      rw [h₂ e h',erase_second (disjoint_left.mp hh.symm h')]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      rw [Strand.ticket_at (mem_range.mp hi)]
      exact h.pieces hd (mem_range.mp hi)
    rw [sum_union hh,sum_congr rfl h₁,sum_congr rfl h₂,← sum_mul,← mul_sum,hs,
      Strand.ticket_sum hp]
    ring

end LastCycles
