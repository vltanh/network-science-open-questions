module

public import Broom.Defs

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {o p u : V} {f : V → V} {T B R : Finset V}

/-- A parent at smaller distance from the root. -/
structure Rooting (G : SimpleGraph V) (o : V) (f : V → V) : Prop where
  root : f o = o
  adj : ∀ v, v ≠ o → G.Adj v (f v)
  down : ∀ v, v ≠ o → G.dist (f v) o < G.dist v o

/-- The direct children of p among T. -/
def children (f : V → V) (p : V) (T : Finset V) := T.filter (fun v => f v = p)

/-- A finite forest below p, closed under the parent function up to p. -/
structure Below (o : V) (f : V → V) (p : V) (T : Finset V) : Prop where
  outside : p ∉ T
  inside : ∀ v ∈ T, v ≠ o ∧ (f v = p ∨ f v ∈ T)

/-- The first branch starts at u, has deeper vertices B, and leaves R as
the forest of other branches. -/
structure Split (o : V) (f : V → V) (p : V) (T : Finset V) (u : V)
    (B R : Finset V) : Prop where
  up : f u = p
  mem : u ∈ T
  branch : Below o f u B
  rest : Below o f p R
  smallB : B ⊂ T
  smallR : R ⊂ T
  notR : u ∉ R
  disj : Disjoint B R
  all : T = insert u (B ∪ R)
  first : children f p T = insert u (children f p R)

lemma rootingExists (C : G.Connected) (o : V) : ∃ f : V → V, Rooting G o f := by
  have step (v : V) : ∃ z : V, (v = o ∧ z = o) ∨
      (v ≠ o ∧ G.Adj v z ∧ G.dist z o < G.dist v o) := by
    by_cases vo : v = o
    · exact ⟨o, Or.inl ⟨vo, rfl⟩⟩
    obtain ⟨w, h⟩ := C.exists_walk_length_eq_dist v o
    cases w with
    | nil => exact False.elim (vo rfl)
    | @cons v z o a w =>
      rw [Walk.length_cons] at h
      exact ⟨z, Or.inr ⟨vo, a, (dist_le w).trans_lt (by omega)⟩⟩
  choose f hf using step
  refine ⟨f, ?_, ?_, ?_⟩
  · exact ((hf o).resolve_right (fun b => b.1 rfl)).2
  · exact fun v vo => ((hf v).resolve_left (fun b => vo b.1)).2.1
  · exact fun v vo => ((hf v).resolve_left (fun b => vo b.1)).2.2

lemma wholeBelow [Fintype V] (o : V) (f : V → V) : Below o f o (univ.erase o) := by
  refine ⟨notMem_erase _ _, ?_⟩
  intro v hv
  exact ⟨(mem_erase.mp hv).1, by by_cases h : f v = o <;> simp [h]⟩

lemma Rooting.firstLayer [Fintype V] [DecidableRel G.Adj] (W : Rooting G o f) (C : G.Connected) :
    children f o (univ.erase o) = G.neighborFinset o := by
  ext v
  simp only [children, mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
  constructor
  · rintro ⟨ne, h⟩
    exact h ▸ (W.adj v ne).symm
  · intro h
    have k := W.down v h.symm.ne
    rw [dist_eq_one_iff_adj.mpr h.symm] at k
    exact ⟨h.symm.ne, C.dist_eq_zero_iff.mp (by omega)⟩

lemma childrenSubset (f : V → V) (p : V) (T : Finset V) : children f p T ⊆ T :=
  filter_subset _ _

lemma childCount (f : V → V) (p : V) (T : Finset V) : #(children f p T) ≤ #T :=
  card_le_card (childrenSubset f p T)

lemma Rooting.iterate (W : Rooting G o f) (v : V) (n : ℕ) :
    G.dist (f^[n] v) o ≤ G.dist v o := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : f^[n] v = o
    · rw [h, W.root, dist_self]
      exact Nat.zero_le _
    exact (W.down _ h).le.trans ih

lemma Rooting.split (W : Rooting G o f) (D : Below o f p T) (hT : T.Nonempty) :
    ∃ u B R, Split o f p T u B R := by
  obtain ⟨u, hu, h⟩ := T.exists_min_image (fun v => G.dist v o) hT
  have down := W.down u (D.inside u hu).1
  have up := (D.inside u hu).2.resolve_right (fun v => (h _ v).not_gt down)
  rw [up] at down
  let B := (T.erase u).filter (fun v => ∃ n : ℕ, f^[n] v = u)
  let R := T.erase u \ B
  have bs : B ⊆ T.erase u := filter_subset _ _
  have rs : R ⊆ T.erase u := fun _ a => (mem_sdiff.mp a).1
  have hb := Finset.ssubset_of_subset_of_ssubset bs (erase_ssubset hu)
  have hr := Finset.ssubset_of_subset_of_ssubset rs (erase_ssubset hu)
  have outside : ∀ v ∈ B, f v ≠ p ∧ (f v = u ∨ f v ∈ B) := by
    intro v hv
    obtain ⟨t, n, it⟩ := mem_filter.mp hv
    cases n with
    | zero => exact False.elim ((mem_erase.mp t).1 it)
    | succ n =>
      rw [Function.iterate_succ_apply] at it
      have ne : f v ≠ p := by
        intro a
        have b := W.iterate p n
        rw [a] at it
        rw [it] at b
        exact down.not_ge b
      refine ⟨ne, ?_⟩
      by_cases a : f v = u
      · exact Or.inl a
      exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr
        ⟨a, (D.inside v (hb.1 hv)).2.resolve_left ne⟩, n, it⟩)
  have dB : Below o f u B :=
    ⟨fun a => notMem_erase u T (bs a), fun v hv =>
      ⟨(D.inside v (hb.1 hv)).1, (outside v hv).2⟩⟩
  have dR : Below o f p R := by
    refine ⟨fun a => D.outside (hr.1 a), ?_⟩
    intro v hv
    have h := D.inside v (hr.1 hv)
    refine ⟨h.1, h.2.imp_right ?_⟩
    intro t
    have avoid (n : ℕ) (hn : f^[n] (f v) = u) : False :=
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨rs hv, n+1, Function.iterate_succ_apply f n v |>.trans hn⟩)
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨avoid 0, t⟩, ?_⟩
    intro b
    obtain ⟨n, hn⟩ := (mem_filter.mp b).2
    exact avoid n hn
  have all : T = insert u (B ∪ R) := by
    rw [show B ∪ R = T.erase u from union_sdiff_of_subset bs, insert_erase hu]
  refine ⟨u, B, R, up, hu, dB, dR, hb, hr, fun a => notMem_erase u T (rs a),
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a), all, ?_⟩
  ext v
  simp only [children, mem_filter, mem_insert]
  constructor
  · rintro ⟨t,e⟩
    by_cases vu : v = u
    · exact Or.inl vu
    exact Or.inr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨vu,t⟩, fun a => (outside v a).1 e⟩, e⟩
  · rintro (rfl | ⟨a,b⟩)
    · exact ⟨hu, up⟩
    exact ⟨hr.1 a,b⟩


lemma Split.notUnion (D : Split o f p T u B R) : u ∉ B ∪ R := by
  simp [D.branch.outside, D.notR]

lemma Split.card (D : Split o f p T u B R) : #T = #B+1+#R := by
  rw [D.all, card_insert_of_notMem D.notUnion, card_union_of_disjoint D.disj]
  omega

lemma Split.layerCard (D : Split o f p T u B R) :
    #(children f p T) = #(children f p R)+1 := by
  rw [D.first, card_insert_of_notMem (fun a => D.notR (childrenSubset _ _ _ a))]

lemma Split.deeperCard (D : Split o f p T u B R) :
    #T - #(children f p T) = #B + (#R - #(children f p R)) := by
  rw [D.card, D.layerCard]
  have := childCount f p R
  omega

lemma Split.sum (D : Split o f p T u B R) (w : V → ℝ) :
    ∑ v ∈ T, w v = w u + ((∑ v ∈ B, w v) + ∑ v ∈ R, w v) := by
  rw [D.all, sum_insert D.notUnion, sum_union D.disj]

lemma Split.layerSum (D : Split o f p T u B R) (w : V → ℝ) :
    ∑ v ∈ children f p T, w v = w u + ∑ v ∈ children f p R, w v := by
  rw [D.first, sum_insert (fun a => D.notR (childrenSubset _ _ _ a))]

lemma Split.edgeSet [Fintype V] [DecidableRel G.Adj] (D : Split o f p T u B R)
    (W : Rooting G o f) (H : Below o f p T) :
    insert p (children f u B) ⊆ G.neighborFinset u := by
  intro v hv
  rw [mem_neighborFinset]
  rcases mem_insert.mp hv with rfl|t
  · rw [← D.up]
    exact W.adj u (H.inside u D.mem).1
  · obtain ⟨b,e⟩ := mem_filter.mp t
    rw [← e]
    exact (W.adj v (D.branch.inside v b).1).symm

lemma Split.parentNotChild (D : Split o f p T u B R) (H : Below o f p T) :
    p ∉ children f u B := fun a => H.outside (D.smallB.1 (childrenSubset _ _ _ a))

end Broom
