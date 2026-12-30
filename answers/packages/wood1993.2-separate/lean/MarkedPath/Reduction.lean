module

public import MarkedPath.Trace

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedPath
open Node

variable {V : Type}

private def triple (H : Core V) (l : List V) : Family V :=
  {[T], [W,T], O H.a :: tail l}

private theorem oldHead (i : V) (l : List V) (e : Edge V) (he : e ∈ used (O i) (tail l)) :
    ∃ j, e.1 = O j := by
  induction l generalizing i with
  | nil =>
    simp [used,tail] at he
    exact ⟨i,by rw [he]⟩
  | cons j l ih =>
    change e ∈ insert (O i,O j) (used (O j) (tail l)) at he
    rcases mem_insert.mp he with rfl|h
    · exact ⟨i,rfl⟩
    · exact ih _ h

private theorem disj (i : V) (l : List V) (x : Node V) (h : ∀ y, x ≠ O y) (z : Node V) :
    (x,z) ∉ used (O i) (tail l) := by
  intro he
  obtain ⟨y,hy⟩ := oldHead _ _ _ he
  exact h _ hy

private theorem three (H : Core V) (l : List V) (hl : Steps (aug H) H.a l H.d)
    (hn : (H.a :: l).Nodup) : pack H U (triple H l) ∧ (triple H l).card = 3 := by
  refine ⟨⟨?_,?_⟩,by simp [triple]⟩
  · intro p hp
    simp only [triple,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · simp [Steps,link]
    · simp [Steps,link]
    · exact ⟨⟨rfl,(register _ _ _).mpr hl⟩,(clean _ _).mpr hn⟩
  · have p := disj H.a l U (by simp)
    have q := disj H.a l W (by simp)
    intro i hi j hj hij
    simp only [triple,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp [used,p,q] at hij ⊢

private theorem priced (H : Core V) (l : List V) (hl : Steps (aug H) H.a l H.d)
    (hz : H.z ∈ l) : price H U (triple H l) = 1/3 := by
  obtain ⟨e,he,key⟩ := (record _ _ hl).mpr (List.mem_cons.mpr (.inr hz))
  have no := disj H.a l S (by simp)
  have eq : e = (O H.z,O H.x) := by
    simp only [marks,mem_insert,mem_singleton] at key
    rcases key with rfl|rfl|key
    · exact (no _ he).elim
    · exact (no _ he).elim
    · exact key
  subst e
  let A := (triple H l).biUnion (used U)
  have m : (O H.z,O H.x) ∈ A := by simp [A,triple,used,he]
  have n (y) : (S,y) ∉ A := by simp [A,triple,used,no]
  unfold price
  rw [← sum_subset (singleton_subset_iff.mpr m) (f := (test H).b) (by
    intro e he neq
    have miss : e ∉ marks H := by
      intro r
      simp only [marks,mem_insert,mem_singleton] at r
      rcases r with rfl|rfl|rfl
      · exact n _ he
      · exact n _ he
      · simp at neq
    simp [test,miss])]
  simp [test,marks]

/-- A free violation always exists, and a core path gives a marked violation. See `lem:assemble`. -/
theorem assemble (V : Type) (H : Core V) (m : Bool) :
    (∃ F, pack H U F ∧ F.card = 3 ∧ price H U F = 0) ∧
    (Through H → ∃ F, hit H U F m) := by
  constructor
  · obtain ⟨p,c⟩ := three H [H.d] (by simp [Steps,aug]) (by simp [H.ad])
    refine ⟨_,p,c,?_⟩
    apply sum_eq_zero
    intro e he
    simp [triple,tail,used] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [test,marks,H.az]
  · rintro ⟨l,r,n,z⟩
    have h := enlarge H _ _ r
    obtain ⟨p,c⟩ := three H l h n
    refine ⟨triple H l, by simp, p, by omega, ?_, ?_, ?_⟩
    · intro _ G g
      rw [c]
      exact atMost g (by simp)
    · rw [priced H _ h z]
      norm_num
    · rw [priced H _ h z,c]
      norm_num [test]

/-- The separation predicate is equivalent to the directed path problem. See `thm:reduction`. -/
theorem reduction (V : Type) (H : Core V) (m : Bool) :
    (∃ i F, hit H i F m) ↔ Through H := by
  constructor
  · rintro ⟨i,F,h⟩
    obtain ⟨rfl,_⟩ := source _ _ _ _ _ h
    apply (extract V H).mp
    by_contra hn
    have eq : price H U F = 0 := by
      apply sum_eq_zero
      intro e he
      obtain ⟨l,hl,hu⟩ := mem_biUnion.mp he
      have hp := h.2.1.1 _ hl
      have ne : e ∉ marks H := fun m => hn ⟨l,hp.1,hp.2,e,hu,m⟩
      simp [test,ne]
    exact (ne_of_gt h.2.2.2.2.1) eq
  · intro h
    exact ⟨U, (assemble V H m).2 h⟩

end MarkedPath
