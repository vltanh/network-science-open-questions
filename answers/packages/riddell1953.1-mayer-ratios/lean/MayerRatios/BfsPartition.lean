module

public import MayerRatios.BfsDistance

@[expose] public section

namespace MayerRatios

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {ι : Type} {p : ι → ℝ}
  {G : SimpleGraph (Option ι)} {u v : Option ι}

namespace Tree

private def previous (G : SimpleGraph (Option ι)) (i : ι) (v : Option ι) : Prop :=
  G.Adj (some i) v ∧ G.dist none (some i) = G.dist none v + 1

private lemma previous_exists (hc : G.Connected) (i : ι) : ∃ v, previous G i v := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist (some i) none
  cases w with
  | @cons _ v _ e w =>
    refine ⟨v,e,?_⟩
    have hu : G.dist (some i) none ≤ G.dist (some i) v + G.dist v none :=
      hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at hu
    rw [Walk.length_cons] at hw
    rw [dist_comm,dist_comm (u := none)]
    have := dist_le w
    omega

variable [Fintype ι]

private lemma least_previous (hc : G.Connected) (p : ι → ℝ) (i : ι) :
    ∃ u, previous G i u ∧ ∀ v, previous G i v → u.elim 0 p ≤ v.elim 0 p := by
  let s := univ.filter (previous G i)
  have h (v : Option ι) : v ∈ s ↔ previous G i v := by simp [s]
  obtain ⟨v,hv⟩ := previous_exists hc i
  obtain ⟨u,hu,hm⟩ := s.exists_min_image (fun w => w.elim 0 p) ⟨v,(h v).mpr hv⟩
  exact ⟨u,(h u).mp hu,fun w hw => hm w ((h w).mpr hw)⟩

private lemma horizontal_edge {t : Tree ι} (hp : Function.Injective p)
    (hne : u ≠ v) (he : t.level u = t.level v) :
    Sym2.mk u v ∈ t.optional p := by
  cases u with
  | none =>
    exact (hne ((t.level_zero_iff v).mp he.symm).symm).elim
  | some i =>
    cases v with
    | none => exact (hne ((t.level_zero_iff (some i)).mp he)).elim
    | some j =>
      rcases lt_or_gt_of_ne (hp.ne (fun h => hne (congrArg some h))) with hl|hg
      · exact mem_optional (.inl ⟨he,hl⟩)
      · rw [Sym2.eq_swap]
        exact mem_optional (.inl ⟨he.symm,hg⟩)

private lemma descending_edge {t : Tree ι} (hp : Function.Injective p)
    (hd : ∀ w, t.level w = G.dist none w)
    (hm : ∀ i w, previous G i w → (t.parent i).elim 0 p ≤ w.elim 0 p)
    (ha : G.Adj u v) (he : t.level u = t.level v + 1) :
    Sym2.mk u v ∈ t.mandatory ∪ t.optional p := by
  cases u with
  | none => simp at he
  | some i =>
    by_cases eq : t.parent i = v
    · rw [← eq]
      exact mem_union_left _ (t.mem_mandatory i)
    have hlev : t.level (t.parent i) = t.level v := by
      rw [level_some,t.level_step] at he
      omega
    have hmin := hm i v ⟨ha,by rw [← hd,← hd]; exact he⟩
    cases v with
    | none => exact (eq ((t.level_zero_iff _).mp hlev)).elim
    | some j =>
      cases hp' : t.parent i with
      | none =>
        rw [hp',level_none,level_some] at hlev
        exact ((t.depth_pos j).ne hlev).elim
      | some k =>
        have hkj : k ≠ j := fun e => eq (hp'.trans (congrArg some e))
        rw [hp',Option.elim_some,Option.elim_some] at hmin
        apply mem_union_right
        apply mem_optional
        exact .inr ⟨he,by rw [hp']; exact hmin.lt_of_ne (hp.ne hkj)⟩

private lemma belongs_of_least {t : Tree ι} (hc : G.Connected) (hp : Function.Injective p)
    (hd : ∀ w, t.level w = G.dist none w)
    (ha : ∀ i, G.Adj (some i) (t.parent i))
    (hm : ∀ i w, previous G i w → (t.parent i).elim 0 p ≤ w.elim 0 p) :
    t.inInterval p G := by
  constructor
  · intro e h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact edge_iff_adj.mpr (ha i)
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      have huv := edge_iff_adj.mp he
      have h₁ : t.level u ≤ t.level v + 1 := by
        rw [hd,hd,← dist_eq_one_iff_adj.mpr huv.symm]
        exact hc.dist_triangle
      have h₂ : t.level v ≤ t.level u + 1 := by
        rw [hd,hd,← dist_eq_one_iff_adj.mpr huv]
        exact hc.dist_triangle
      rcases lt_trichotomy (t.level u) (t.level v) with hl|he|hg
      · rw [Sym2.eq_swap]
        exact descending_edge hp hd hm huv.symm (by omega)
      · exact mem_union_right _ (horizontal_edge hp huv.ne he)
      · exact descending_edge hp hd hm huv (by omega)

/-- Selecting the least-priority predecessor on a shortest path from each vertex. -/
lemma exists_interval (hc : G.Connected) (hp : Function.Injective p) :
    ∃ t : Tree ι, t.inInterval p G := by
  choose par hpar hmin using least_previous hc p
  let t : Tree ι :=
    { parent := par
      depth := fun i => G.dist none (some i)
      step := fun i => by
        have h := (hpar i).2
        cases he : par i <;> simpa [he] using h }
  have hd (v : Option ι) : t.level v = G.dist none v := by
    cases v with
    | none => exact dist_self.symm
    | some i => rfl
  exact ⟨t,belongs_of_least hc hp hd (fun i => (hpar i).1) hmin⟩

end Tree

/-- Connected graphs partition into breadth-first intervals at distinct priorities. -/
theorem penrosePartition [Fintype ι] {p : ι → ℝ} (hp : Function.Injective p)
    (G : SimpleGraph (Option ι)) :
    (G.Connected ↔ ∃! t : Tree ι, t.inInterval p G) ∧
    (∀ t : Tree ι, t.inInterval p G →
      G.Connected ∧ ∀ i, t.depth i = G.dist none (some i)) := by
  refine ⟨⟨fun hc => ?_, fun h => ?_⟩,fun t h => ⟨h.connected, fun i => h.level_eq_dist (some i)⟩⟩
  · obtain ⟨t,ht⟩ := Tree.exists_interval hc hp
    exact ⟨t,ht,fun s hs => hs.unique ht⟩
  · obtain ⟨t,ht,_⟩ := h
    exact ht.connected

end
end MayerRatios
