module

public import MayerRatios.BfsEdges

@[expose] public section

namespace MayerRatios.Tree

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t s : Tree ι} {p : ι → ℝ}
  {G : SimpleGraph (Option ι)} {u v : Option ι}

lemma edge_iff_adj :
    Sym2.mk u v ∈ G.edgeFinset ↔ G.Adj u v :=
  SimpleGraph.mem_edgeFinset.trans (G.mem_edgeSet)

lemma parentWalk (h : t.mandatory ⊆ G.edgeFinset) (v : Option ι) :
    ∃ w : G.Walk v none, w.length = t.level v := by
  suffices a : ∀ n v, t.level v = n → ∃ w : G.Walk v none, w.length = t.level v from
    a _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_|i) he
    · exact ⟨.nil,rfl⟩
    · rw [level_some,t.level_step] at he
      obtain ⟨w,hw⟩ := ih (t.level (t.parent i)) (by omega) (t.parent i) rfl
      refine ⟨.cons (edge_iff_adj.mp (h (mem_mandatory t i))) w, ?_⟩
      rw [Walk.length_cons,hw,level_some,t.level_step]

lemma connected_of_mandatory (h : t.mandatory ⊆ G.edgeFinset) : G.Connected := by
  refine (connected_iff_exists_forall_reachable G).mpr ⟨none, fun v => ?_⟩
  obtain ⟨w,_⟩ := parentWalk h v
  exact ⟨w.reverse⟩

lemma inInterval.connected (h : t.inInterval p G) : G.Connected :=
  connected_of_mandatory h.1

lemma inInterval.level_le (h : t.inInterval p G) (w : G.Walk u v) :
    t.level u ≤ t.level v + w.length := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have hb := level_bound (h.2 (edge_iff_adj.mpr e.symm))
    rw [Walk.length_cons]
    omega

/-- Parent chains are shortest paths in every graph of the interval. -/
lemma inInterval.level_eq_dist (h : t.inInterval p G) (v : Option ι) :
    t.level v = G.dist none v := by
  rw [dist_comm]
  apply le_antisymm
  · obtain ⟨w,hw⟩ := h.connected.exists_walk_length_eq_dist v none
    simpa only [hw,level_none,zero_add] using h.level_le w
  · obtain ⟨w,hw⟩ := parentWalk h.1 v
    exact (dist_le w).trans_eq hw

lemma inInterval.minimal (h : t.inInterval p G) (h' : s.inInterval p G) (i : ι) :
    t.parent i = s.parent i ∨ (t.parent i).elim 0 p < (s.parent i).elim 0 p := by
  apply parent_priority (h.2 (h'.1 (s.mem_mandatory i)))
  change t.level (some i) = t.level (s.parent i) + 1
  rw [h.level_eq_dist,h.level_eq_dist,← h'.level_eq_dist,← h'.level_eq_dist]
  exact s.level_step i

lemma inInterval.unique (h : t.inInterval p G) (h' : s.inInterval p G) : t = s := by
  apply parent_injective
  funext i
  rcases h.minimal h' i with he|hlt
  · exact he
  rcases h'.minimal h i with he|hgt
  · exact he.symm
  · exact (not_lt.mpr hgt.le hlt).elim

end
end MayerRatios.Tree
