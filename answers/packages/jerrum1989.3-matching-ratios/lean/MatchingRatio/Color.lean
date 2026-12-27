module

public import MatchingRatio.Band

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- H is one part of a bipartition. -/
def Split (G : Edges V) (H : Finset V) :=
  ∀ x y : V, ({x,y} : Finset V) ∈ G → (x ∈ H ↔ y ∉ H)

theorem partner (g : Pairs G) (n : N ∈ states G A) (xs : x ∉ A) :
    ∃ y : V, ({x,y} : Finset V) ∈ N := by
  have p := (state_free n x).not.mpr xs
  unfold free at p
  push Not at p
  obtain ⟨e,he,xe⟩ := p
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (g _ (state_sub n he))
  simp only [mem_insert,mem_singleton] at xe
  rcases xe with rfl|rfl
  · exact ⟨v,he⟩
  exact ⟨u,by rwa [pair_comm]⟩

theorem matched_le (g : Pairs G) (n : N ∈ states G A) (v : V) (d : Disjoint B A)
    (into : ∀ x ∈ B, ∀ y : V, ({x,y} : Finset V) ∈ N → y ∈ D) :
    #B ≤ #D := by
  classical
  let _ : Nonempty V := ⟨v⟩
  have p (x) (xb : x ∈ B) := partner g n (disjoint_left.mp d xb)
  choose! f hf using p
  apply card_le_card_of_injOn f (fun x h => into x h _ (hf x h))
  intro x hx y hy xy
  have e := hf x hx
  rw [xy] at e
  have eq := state_mat n _ e _ (hf y hy) (f y) (by simp) (by simp)
  have a : x ≠ f y := by
    intro bad
    rw [bad] at e
    simpa using g _ (state_sub n e)
  have k : x ∈ ({y,f y} : Finset V) := eq ▸ mem_insert_self x ({f y} : Finset V)
  simpa [a] using k

omit [DecidableEq V] in
theorem Model.has_perfect (h : Model G b K) : (states G ∅).Nonempty := by
  by_contra! h0
  have p := h.perfect
  simp [Z,h0] at p

variable [Fintype V]

theorem Model.none_same (h : Model G b K) (s : Split G H) (ux : u ∈ H) (vx : v ∈ H) :
    states G {u,v} = ∅ := by
  obtain ⟨M,m⟩ := h.has_perfect
  have a : #H ≤ #Hᶜ :=
    matched_le h.graph m u (disjoint_empty_right H) (fun x hx y e =>
      mem_compl.mpr ((s x y (state_sub m e)).mp hx))
  have none : states G {u,v} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro N n
    have dis : Disjoint Hᶜ ({u,v} : Finset V) := by
      exact disjoint_compl_left.mono_right (insert_subset ux (singleton_subset_iff.mpr vx))
    have p : #Hᶜ ≤ #(H.erase u) := by
      apply matched_le h.graph n u dis
      intro x hx y e
      have neq : y ≠ u := fun eq => fresh n (mem_insert_self _ _) (by simp [eq] :
        u ∈ ({x,y} : Finset V)) e
      have eq := s y x (show ({y,x} : Finset V) ∈ G by rw [pair_comm]; exact state_sub n e)
      exact mem_erase.mpr ⟨neq,eq.mpr (mem_compl.mp hx)⟩
    exact not_lt_of_ge (a.trans p) (card_erase_lt_of_mem ux)
  exact none

theorem Model.same (h : Model G b K) (s : Split G H) (ux : u ∈ H) (vx : v ∈ H) :
    C G b u v = 0 := by
  simp [C,ratio,h.none_same s ux vx]

theorem Model.cross_part (h : Model G b K) (s : Split G H) (ux : u ∈ H)
    (vx : v ∈ H) (e : ({v,y} : Finset V) ∈ G) :
    C G b u y * height G b v ≤ 2 * height G b u := by
  have k := h.grow (show ({y,v} : Finset V) ∈ G by rwa [pair_comm]) u
  rwa [h.same s ux vx,zero_mul,add_zero] at k

end MatchingRatio
