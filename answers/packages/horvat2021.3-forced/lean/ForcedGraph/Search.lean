module

public import ForcedGraph.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ForcedGraph

/-- Splitting a system along an assigned separator, `thm:separate`. -/
theorem separate {V Q : Type}
    (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (U S L R : Finset V)
    (hp : ∀ i, i ∈ U ↔ i ∈ S ∨ i ∈ L ∨ i ∈ R)
    (hs : Disjoint S L) (ht : Disjoint S R) (hd : Disjoint L R) :
    (∃ f, Good allow out test U f ∧ Avoid out L R f ∧ Avoid out R L f) ↔
    (∃ s, Good allow out test S s ∧
      (∃ f, Good (narrow allow out test S R s) out test L f) ∧
      (∃ g, Good (narrow allow out test S L s) out test R g)) := by
  classical
  have us {i} (hi : i ∈ S) := (hp i).mpr (Or.inl hi)
  have ul {i} (hi : i ∈ L) := (hp i).mpr (Or.inr (Or.inl hi))
  have ur {i} (hi : i ∈ R) := (hp i).mpr (Or.inr (Or.inr hi))
  constructor
  · rintro ⟨f,hg,hl,hr⟩
    refine ⟨f,?_,⟨f,?_⟩,⟨f,?_⟩⟩
    · intro i hi
      exact ⟨(hg i (us hi)).1,fun j hj => (hg i (us hi)).2 j (us hj)⟩
    · intro i hi
      obtain ⟨a,e⟩ := hg i (ul hi)
      exact ⟨⟨a,hl i hi,fun j hj => ⟨e j (us hj),(hg j (us hj)).2 i (ul hi)⟩⟩,
        fun j hj => e j (ul hj)⟩
    · intro i hi
      obtain ⟨a,e⟩ := hg i (ur hi)
      exact ⟨⟨a,hr i hi,fun j hj => ⟨e j (us hj),(hg j (us hj)).2 i (ur hi)⟩⟩,
        fun j hj => e j (ur hj)⟩
  rintro ⟨s,hS,⟨f,hL⟩,⟨g,hR⟩⟩
  let F (i : V) := if i ∈ S then s i else if i ∈ L then f i else g i
  have es {i} (hi : i ∈ S) : F i = s i := by simp [F,hi]
  have el {i} (hi : i ∈ L) : F i = f i := by
    simp [F,hi,disjoint_right.mp hs hi]
  have er {i} (hi : i ∈ R) : F i = g i := by
    simp [F,disjoint_right.mp ht hi,disjoint_right.mp hd hi]
  refine ⟨F,?_,?_,?_⟩
  · intro i hi
    rcases (hp i).mp hi with a | a | a
    · rw [es a]
      refine ⟨(hS i a).1,?_⟩
      intro j hj
      rcases (hp j).mp hj with b | b | b
      · rw [es b]; exact (hS i a).2 j b
      · rw [el b]; exact ((hL j b).1.2.2 i a).2
      · rw [er b]; exact ((hR j b).1.2.2 i a).2
    · rw [el a]
      refine ⟨(hL i a).1.1,?_⟩
      intro j hj
      rcases (hp j).mp hj with b | b | b
      · rw [es b]; exact ((hL i a).1.2.2 j b).1
      · rw [el b]; exact (hL i a).2 j b
      · exact fun h => ((hL i a).1.2.1 j b h).elim
    · rw [er a]
      refine ⟨(hR i a).1.1,?_⟩
      intro j hj
      rcases (hp j).mp hj with b | b | b
      · rw [es b]; exact ((hR i a).1.2.2 j b).1
      · exact fun h => ((hR i a).1.2.1 j b h).elim
      · rw [er b]; exact (hR i a).2 j b
  · intro i hi
    rw [el hi]
    exact (hL i hi).1.2.1
  · intro i hi
    rw [er hi]
    exact (hR i hi).1.2.1

end ForcedGraph
