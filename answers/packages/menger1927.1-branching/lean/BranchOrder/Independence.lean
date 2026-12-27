module

public import BranchOrder.Realize

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


theorem interval_local : LocallyConnectedSpace unitInterval := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x O ho
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp ho
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, ?_, sub⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  change IsPreconnected (Subtype.val '' ((Subtype.val : unitInterval → ℝ) ⁻¹' Metric.ball x.val r))
  rw [image_preimage_eq_inter_range, Subtype.range_coe, Real.ball_eq_Ioo]
  exact (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected

/-- Origins of a positive finite number of intervals in the standard star. -/
abbrev roots (k : ℕ) : Fin (k + 1) → unitInterval := fun _ => 0

theorem star_local (k : ℕ) : LocallyConnectedSpace (Bouquet (roots k)) := by
  let f : Fin (k + 1) × unitInterval → Bouquet (roots k) :=
    fun a => spoke (roots k) a.1 a.2
  have cf : Continuous f := continuous_prod_of_discrete_left.mpr (continuous_spoke (roots k))
  have sf : Surjective f := by
    intro x
    obtain ⟨i, eq⟩ := on_spoke (roots k) x
    exact ⟨(i, coord (roots k) i x), eq⟩
  have := interval_local
  exact (cf.isClosedMap.isQuotientMap cf sf).isCoinducing.locallyConnectedSpace

theorem star_arm {k : ℕ} {a : unitInterval → Bouquet (roots k)}
    (ca : Continuous a) (inj : Injective a) (base : a 0 = vertex (roots k)) :
    ∃ i, ∀ t, spoke (roots k) i (coord (roots k) i (a t)) = a t := by
  have diff (t : unitInterval) (ne : t ≠ 0) : a t ≠ vertex (roots k) :=
    fun h => ne (inj (h.trans base.symm))
  obtain ⟨i, changed⟩ := some_coord (roots k) (diff 1 one_ne_zero)
  have out : vertex (roots k) ∉ a '' Ioi (0 : unitInterval) := by
    rintro ⟨t, pos, eq⟩
    exact diff t (unitInterval.pos_iff_ne_zero.mp pos) eq
  have in_arm : spoke (roots k) i (coord (roots k) i (a 1)) ∈ a '' Ioi (0 : unitInterval) :=
    ⟨1, unitInterval.pos_iff_ne_zero.mpr one_ne_zero, (off_center (roots k) changed).symm⟩
  have sub := single_spoke (roots k) (isPreconnected_Ioi.image a ca.continuousOn) out i in_arm
  refine ⟨i, fun t => ?_⟩
  have mem : a t ∈ range (spoke (roots k) i) := by
    by_cases e : t = 0
    · rw [e, base]
      exact ⟨_, spoke_base _ _⟩
    · exact sub ⟨t, unitInterval.pos_iff_ne_zero.mpr e, rfl⟩
  obtain ⟨y, hy⟩ := mem
  rw [← hy, coord_spoke]

theorem star_fans (k j : ℕ) : HasFan (vertex (roots k)) j ↔ j ≤ k + 1 := by
  constructor
  · rintro ⟨a, arms, dis⟩
    choose f hf using (fun i => star_arm (arms i).1 (arms i).2.1 (arms i).2.2)
    have meet (i l : Fin j) (eq : f i = f l)
        (le : coord (roots k) (f i) (a i 1) ≤ coord (roots k) (f l) (a l 1)) : i = l := by
      by_contra ne
      let g := coord (roots k) (f l) ∘ a l
      have con := isPreconnected_range ((continuous_coord (roots k) (f l)).comp (arms l).1)
      have base : (0 : unitInterval) ∈ range g := by
        refine ⟨0, ?_⟩
        rw [show g 0 = coord (roots k) (f l) (a l 0) from rfl, (arms l).2.2]
        rfl
      have mem : coord (roots k) (f i) (a i 1) ∈ range g :=
        con.ordConnected.out base (mem_range_self 1) ⟨(coord (roots k) (f i) (a i 1)).2.1, le⟩
      obtain ⟨t, ht⟩ := mem
      have hit : a i 1 = a l t := by
        calc
          a i 1 = spoke (roots k) (f i) (coord (roots k) (f i) (a i 1)) := (hf i 1).symm
          _ = spoke (roots k) (f l) (g t) := by rw [ht, eq]
          _ = a l t := hf l t
      exact one_ne_zero ((arms i).2.1 ((dis i l ne 1 t hit).trans (arms i).2.2.symm))
    have inj : Injective f := by
      intro i l eq
      exact (le_total _ _).elim (meet i l eq) (fun le => (meet l i eq.symm le).symm)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
  · intro le
    let f := Fin.castLE le
    refine ⟨fun i => spoke (roots k) (f i), fun i => ⟨continuous_spoke _ _,
      (spoke_inverse _ _).injective, spoke_base _ _⟩, ?_⟩
    intro i l ne t u e
    have diff : f i ≠ f l := fun eq => ne (Fin.castLE_injective le eq)
    have zero : t = roots k (f i) :=
      (coord_spoke (roots k) _ t).symm.trans
        ((congrArg (coord (roots k) (f i)) e).trans (coord_other (roots k) diff u))
    rw [zero]
    exact spoke_base _ _

/-- The positive branching order and the largest fan size can be chosen independently. See `thm:independent`. -/
theorem independent (n k : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧ ∃ p : X,
        Profile p (n + 1) ∧ ∀ j, HasFan p j ↔ j ≤ k := by
  cases k with
  | zero =>
    obtain ⟨X, met, sc, con, loc, p, prof, _, no⟩ := counterexample n
    refine ⟨X, met, sc, con, loc, p, prof, fun j => ⟨?_, ?_⟩⟩
    · intro hj
      by_contra gt
      exact no p j (lt_of_not_ge gt) hj
    · intro hz
      obtain rfl := Nat.eq_zero_of_le_zero hz
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k =>
    have := connected_bouquet (roots k)
    have := star_local k
    obtain ⟨X, met, sc, con, loc, p, _, _, prof, _, fan⟩ :=
      realize (Bouquet (roots k)) (vertex (roots k)) n
    exact ⟨X, met, sc, con, loc, p, prof, fun j => (fan j).trans (star_fans k j)⟩

end BranchOrder
