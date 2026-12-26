module

public import FactorObstructions.Reduce
public import FactorObstructions.Support

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

omit [Fintype V] in
lemma restrict_subset (G : Graph V E) (x : E → ℝ) (S : Finset V) :
    pos (G.restrict S x) ⊆ pos x := fun _ he =>
  mem_pos.mpr (restrict_pos (mem_pos.mp he)).2

omit [Fintype V] in
lemma Matching.of_subset {y : E → ℝ} (m : G.Matching y M) (hs : pos y ⊆ pos x) :
    G.Matching x M :=
  ⟨fun _ he => mem_pos.mp (hs (mem_pos.mpr (m.positive _ he))), m.covers⟩

universe u

private lemma by_rank (E : Type*) [Fintype E] (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {G : Graph V E} {x : E → ℝ},
    Fintype.card V + (pos x).card = n → G.Fractional x → G.Integral x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G x hn h
    have tight_case (y : E → ℝ) (hy : G.Fractional y) (hs : pos y ⊆ pos x)
        (ht : G.Tight y) : G.Integral y := by
      obtain ⟨S, ha, hc⟩ := ht
      have side {T : Finset V} (ho : Odd T.card) (hlt : 1 < Tᶜ.card)
          (he : ∑ e ∈ G.cut T, y e = 1) : (G.contract T).Integral (G.restrict T y) := by
        have hr : Fintype.card (Option ↥T) + (pos (G.restrict T y)).card < n := by
          rw [← hn]
          exact Nat.add_lt_add_of_lt_of_le (contracted_lt hlt)
            (card_le_card ((G.restrict_subset y T).trans hs))
        exact ih _ hr rfl (hy.contract ho he)
      exact Integral.join (side ha.odd ha.right hc)
        (side (odd_compl hy.even ha.odd) (by simpa using ha.left)
          (by rwa [complement]))
    by_cases ht : G.Tight x
    · exact tight_case x h (Subset.refl _) ht
    intro w
    obtain ⟨M,m⟩ := h.exists_matching
    by_cases hw : weight w x ≤ ∑ e ∈ M, w e
    · exact ⟨M,m,hw⟩
    obtain ⟨r,st⟩ := m.step h ht (lt_of_not_ge hw)
    have hy := st.fractional m h
    have hi : G.Integral (reduce x M r) := by
      rcases st.progress m with hlt|ht'
      · have hr : Fintype.card V + (pos (reduce x M r)).card < n := by omega
        exact ih _ hr rfl hy
      exact tight_case _ hy st.subset ht'
    obtain ⟨N,hN,hg⟩ := hi w
    exact ⟨N,hN.of_subset st.subset,(st.improve (lt_of_not_ge hw)).trans hg⟩

/-- The odd cut inequalities suffice to round every linear objective on
fractional perfect matchings, using only edges of positive weight. -/
theorem Fractional.integral (h : G.Fractional x) : G.Integral x :=
  by_rank E _ rfl h

end FactorObstructions.Graph
