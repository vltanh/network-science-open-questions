module

public import MayerRatios.FrontAttachEdges

@[expose] public section

namespace MayerRatios.Front.Attachment

open Finset SimpleGraph Nbc
open scoped Classical
noncomputable section

variable {V : Type} {F G : Finset (Sym2 V)} {S : Finset V} {u v : V}

/-- The new vertex is last in the coordinate order. -/
def raise (c : V → ℝ) (a : Option V) : ℝ := a.elim 0 c

lemma raise_inj {c : V → ℝ} (hc : Function.Injective c) (hn : ∀ i, c i < 0) :
    Function.Injective (raise c) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact ((hn b).ne h.symm).elim
  · exact ((hn a).ne h).elim
  exact congrArg some (hc h)

lemma coords (V : Type) [Fintype V] : ∃ c : V → ℝ, Function.Injective c ∧ ∀ i, c i < 0 := by
  let e := Fintype.equivFin V
  refine ⟨fun i => -((e i).val:ℝ) - 1,fun i j hij => ?_,fun i => ?_⟩
  · exact e.injective (Fin.ext (by exact_mod_cast neg_injective (sub_left_inj.mp hij)))
  exact sub_neg.mpr ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt zero_lt_one)

lemma key_free (c : V → ℝ) (u v : V) :
    edgeKey (raise c) s(some u,some v) = edgeKey c s(u,v) := rfl

lemma end_key {c : V → ℝ} (hn : ∀ i, c i < 0) (u v : V) :
    edgeKey (raise c) s(some u,some v) < edgeKey (raise c) s(some u,none) := by
  rw [key_free,key_mk (show raise c (some u) ≤ raise c none from (hn u).le)]
  rcases le_or_gt (c u) (c v) with h|h
  · rw [key_mk h]
    exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,hn v⟩)
  rw [Sym2.eq_swap (a := u) (b := v),key_mk h.le]
  exact Prod.Lex.lt_iff.mpr (.inl h)

/-- No edge at the old endpoint can have higher priority than the incident edge. -/
lemma no_spoke_active {c : V → ℝ} (hn : ∀ i, c i < 0)
    (H : Finset (Sym2 (Option V))) (u : V) : ¬Active (raise c) H (spoke V u) := by
  intro ha
  obtain ⟨w⟩ := active_iff.mp ha
  cases w with
  | cons hadj _ =>
    have hk := (mem_filter.mp (adj_iff.mp hadj).1).2
    rename_i v _
    cases v with
    | none => exact (lt_irrefl _ hk)
    | some j => exact (end_key hn u j).not_gt hk

lemma connected_leaf (h : (graph F).Connected) (j : V) :
    (graph (enlarge F {j})).Connected := by
  let E := graph (enlarge F {j})
  have h₀ : E.Adj (some j) none := adj_iff.mpr ⟨spoke_iff.mpr (mem_singleton_self j),by simp⟩
  let e : graph F →g E := {
    toFun := some
    map_rel' := fun h => adj_iff.mpr
      ⟨free_iff.mpr (adj_iff.mp h).1,(Option.some_injective _).ne (adj_iff.mp h).2⟩ }
  have hr (a : Option V) : E.Reachable (some j) a := by
    cases a with
    | none => exact h₀.reachable
    | some a => exact (h j a).map e
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

/-- Collapse the new vertex onto its unique neighbour. -/
def collapse (j : V) (a : Option V) := a.elim j id

lemma project_edge {c : V → ℝ} {j : V} {a b : Option V}
    (h : (graph (higher (raise c) (enlarge F {j}) s(some u,some v))).Adj a b) :
    (graph (higher c F s(u,v))).Reachable (collapse j a) (collapse j b) := by
  obtain ⟨hmem,hne⟩ := adj_iff.mp h
  obtain ⟨he,hk⟩ := mem_filter.mp hmem
  cases a with
  | none =>
    cases b with
    | none => exact .rfl
    | some b =>
      obtain rfl := mem_singleton.mp (root_iff.mp he)
      exact .rfl
  | some a =>
    cases b with
    | none =>
      obtain rfl := mem_singleton.mp (spoke_iff.mp he)
      exact .rfl
    | some b =>
      rw [key_free,key_free] at hk
      exact (adj_iff.mpr ⟨mem_filter.mpr ⟨free_iff.mp he,hk⟩,
        fun h => hne (congrArg some h)⟩).reachable

lemma project_walk {c : V → ℝ} {j : V} {a b : Option V}
    (w : (graph (higher (raise c) (enlarge F {j}) s(some u,some v))).Walk a b) :
    (graph (higher c F s(u,v))).Reachable (collapse j a) (collapse j b) := by
  induction w with
  | nil => exact .rfl
  | cons h _ ih => exact (project_edge h).trans ih

lemma project_active {c : V → ℝ} {j : V} {e : Sym2 V}
    (h : Active (raise c) (enlarge F {j}) (free V e)) : Active c F e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [free_edge,active_iff] at h
    obtain ⟨w⟩ := h
    exact active_iff.mpr (project_walk w)

lemma survives_leaf {c : V → ℝ} (hn : ∀ i, c i < 0) (h : F ∈ survivors c G)
    {j : V} (hj : j ∈ S) :
    enlarge F {j} ∈ survivors (raise c) (enlarge G S) := by
  obtain ⟨hs,hg,ha⟩ := survives_iff.mp h
  refine survives_iff.mpr ⟨enlarge_mono hs (singleton_subset_iff.mpr hj),connected_leaf hg j,
    fun e he => ?_⟩
  rcases mem_union.mp he with h|h
  · obtain ⟨a,ha',rfl⟩ := mem_map.mp h
    exact fun hi => ha a ha' (project_active hi)
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  exact no_spoke_active hn _ _

lemma count_leaf {c : V → ℝ} (hn : ∀ i, c i < 0) (G : Finset (Sym2 V)) (S : Finset V) :
    #(survivors c G) * #S ≤ #(survivors (raise c) (enlarge G S)) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => enlarge p.1 {p.2})
    (fun p h => survives_leaf hn (mem_product.mp h).1 (mem_product.mp h).2)
    (fun p _ q _ he => ?_)
  obtain ⟨h₁,h₂⟩ := enlarge_inj he
  exact Prod.ext h₁ (singleton_injective h₂)

end
end MayerRatios.Front.Attachment
