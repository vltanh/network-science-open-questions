module

public import Arms.Match

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


/-- Optimal frontiers count the local chambers and define simply branched arms. See `thm:chambers`. -/
theorem chambers {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} (atp : At False p n)
    {O : Set X} (op : IsOpen O) (pc : p ∈ O) (c : IsPreconnected O)
    (lo : Floor False p n O) :
    ∃ x : Fin n → X, (∀ i, x i ∈ O \ {p}) ∧
      (∀ y ∈ O \ {p}, ∃! i, y ∈ Chamber p O (x i)) ∧
      Family False p (fun i => insert p (Chamber p O (x i))) := by
  obtain ⟨U, a, s, F, pre, e⟩ := cut_small atp (op.mem_nhds pc)
  have meets : ∀ i, ∃ x, x ∈ F i :=
    private_point lo a (subset_closure.trans s) pre e
  choose x hx using meets
  let C := fun i => Chamber p O (x i)
  have m : ∀ i, x i ∈ O \ {p} :=
    fun i => inner a.1 s (e.symm ▸ (subset_iUnion F i (hx i)))
  have xi : ∀ i, x i ∈ C i := fun i => mem_connectedComponentIn (m i)
  have d : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
    intro i j ij
    refine disjoint_left.mpr fun z iz jz => ?_
    have eq : C i = C j := same iz jz
    exact disjoint_left.mp (separation op lo a.1 s pre e i j ij (x i) (hx i))
      (show x j ∈ C i from eq.symm ▸ xi j) (hx j)
  have small := matched atp op pc c x m d
  refine ⟨x, m, ?_, ?_, ?_⟩
  · intro y my
    have yp : p ≠ y := Ne.symm my.2
    obtain ⟨V, b, sub, cov, _⟩ := small {y}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds yp)
    obtain ⟨z, zy, zv⟩ := hit op pc c my b.1 (fun q => sub q rfl)
    obtain ⟨i, zi⟩ := mem_iUnion.mp (cov zv)
    have yi : y ∈ C i := by rw [← show Chamber p O y = C i from same zy zi]; exact mem_connectedComponentIn my
    exact ⟨i, yi, fun j yj => by
      by_contra ne
      exact disjoint_left.mp (d j i ne) yj yi⟩
  · intro i
    refine ⟨mem_insert _ _, ?_, ?_⟩
    · have ne : p ≠ x i := Ne.symm (m i).2
      refine ⟨{x i}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds ne, fun V v t => ?_⟩
      rw [trace_chamber op v.1]
      exact hit op pc c (m i) v.1 fun q => t q rfl
    · intro W w
      obtain ⟨V, b, sub, _, pr⟩ := small W w
      exact ⟨V, b, sub, pr i⟩
  · intro i j ne z iz jz
    by_contra zp
    exact disjoint_left.mp (d i j ne) (iz.resolve_left zp) (jz.resolve_left zp)

/-- A saturated family exists at every point of positive finite branching order for arbitrary neighborhoods. See `thm:local`. -/
theorem localSaturation {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} (hn : 0 < n) (h : At False p n) :
    ∃ B : Fin n → Set X, Saturated False p B := by
  by_cases e : n = 1
  · subst n
    exact ⟨_, singleton h⟩
  obtain ⟨O, m, lo⟩ := h.1
  let W := connectedComponentIn (interior O) p
  have op : IsOpen W := isOpen_interior.connectedComponentIn
  have pc : p ∈ W := mem_connectedComponentIn (mem_interior_iff_mem_nhds.mpr m)
  have sub : W ⊆ O := (connectedComponentIn_subset _ _).trans interior_subset
  have lw : Floor False p n W := fun U u t => lo U u (t.trans sub)
  obtain ⟨_, _, _, fam⟩ := chambers h op pc isPreconnected_connectedComponentIn lw
  obtain ⟨B, _, sat⟩ := extend (by omega) fam
  exact ⟨B, sat⟩

end Arms
