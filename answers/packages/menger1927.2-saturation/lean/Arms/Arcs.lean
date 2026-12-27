module

public import Arms.Bands

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


theorem crosses {X : Type} [TopologicalSpace X] {A U : Set X} {p q : X}
    (c : IsPreconnected A) (a : p ∈ A) (b : q ∈ A) (u : p ∈ U) (v : q ∉ U) :
    (rim A U).Nonempty := by
  let _ := isPreconnected_iff_preconnectedSpace.mp c
  rw [relative, image_nonempty, nonempty_frontier_iff]
  refine ⟨⟨⟨p, a⟩, u⟩, fun e => v ?_⟩
  have t : (⟨q, b⟩ : A) ∈ Subtype.val ⁻¹' U := by rw [e]; exact mem_univ _
  exact t

theorem arc_simple {X : Type} [MetricSpace X] (o : Prop) {a : unitInterval → X}
    (c : Continuous a) (d : Injective a) : Simple o (a 0) (range a) := by
  have h : (0 : unitInterval) < 1 := zero_lt_one (α := ℝ)
  refine ⟨mem_range_self _, ?_, ?_⟩
  · refine ⟨{a 1}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds (d.ne h.ne),
      fun U u s => crosses (isConnected_range c).2 (mem_range_self 0) (mem_range_self 1)
        (mem_of_mem_nhds u.1) (fun t => s t rfl)⟩
  intro O m
  obtain ⟨t, pos, it⟩ := exists_Ico_subset_of_mem_nhds
    ((c.continuousAt (x := 0)).preimage_mem_nhds (interior_mem_nhds.mpr m)) ⟨1, h⟩
  have emb := (c.isClosedEmbedding d).isInducing
  obtain ⟨W, w, ew⟩ := emb.isOpen_iff.mp (isOpen_Iio (a := t))
  let U := W ∩ interior O
  have op : IsOpen U := w.inter isOpen_interior
  have eq : a ⁻¹' U = Iio t := by
    rw [show U = W ∩ interior O from rfl, preimage_inter, ew]
    exact inter_eq_left.mpr (fun _ e => it ⟨bot_le, e⟩)
  have e0 : 0 ∈ a ⁻¹' U := by rw [eq]; exact pos
  refine ⟨U, ⟨op.mem_nhds e0, fun _ => op⟩,
    inter_subset_right.trans interior_subset, Set.Subsingleton.isPreconnected ?_⟩
  have single : ∀ x ∈ rim (range a) U, x = a t := by
    rintro x hx
    obtain ⟨z, rfl⟩ := hx.1.1
    have lo : z ∈ closure (Iio t) := by
      rw [← eq, emb.closure_eq_preimage_closure_image, image_preimage_eq_inter_range, inter_comm]
      exact hx.1.2
    have l : z ≤ t := (isClosed_Iic (a := t)).closure_subset_iff.mpr Iio_subset_Iic_self lo
    have r : ¬ z < t := fun v => (rim_sub _ _ hx).2
      (op.interior_eq.symm ▸ (show a z ∈ U from (show z ∈ a ⁻¹' U by rw [eq]; exact v)))
    exact congrArg a (le_antisymm l (le_of_not_gt r))
  exact fun x hx y hy => (single x hx).trans (single y hy).symm

/-- Extend the ranges of a prescribed fan to saturated arms. See `cor:fan`. -/
theorem fromFan {X : Type} [MetricSpace X] {p : X} (o : Prop)
    {n : ℕ} {a : Fin n → unitInterval → X} (hn : 2 ≤ n) (h : Fan p a) :
    ∃ B : Fin n → Set X, (∀ i, range (a i) ⊆ B i) ∧ Saturated o p B := by
  refine extend hn (A := fun i => range (a i)) ⟨?_, ?_⟩
  · intro i
    obtain ⟨c, d, e⟩ := h.1 i
    rw [← e]
    exact arc_simple o c d
  · rintro i j ij x ⟨t, rfl⟩ ⟨u, eq⟩
    exact h.2 _ _ ij _ _ eq.symm

theorem rim_univ {X : Type} [TopologicalSpace X] (U : Set X) :
    rim univ U = frontier U := by
  rw [frontier_eq_closure_inter_closure, rim, univ_inter, univ_inter, show univ \ U = Uᶜ by ext; simp]

/-- At branching order one the whole ambient space is a maximal arm. See `prop:singleton`. -/
theorem singleton {X : Type} [TopologicalSpace X] {p : X} {o : Prop} (h : At o p 1) :
    Saturated o p (fun _ : Fin 1 => univ) := by
  refine ⟨⟨fun _ => ⟨mem_univ _, ?_, ?_⟩, fun i j ne => (ne (Subsingleton.elim i j)).elim⟩,
    fun B _ _ i => subset_univ _⟩
  · obtain ⟨O, m, lo⟩ := h.1
    refine ⟨O, m, fun U u s => ?_⟩
    rw [rim_univ, ← ne_empty_iff_nonempty]
    intro e
    have f : Few (frontier U) 0 :=
      ⟨Fin.elim0, fun i => i.elim0, e.trans (iUnion_of_empty _).symm⟩
    exact Nat.not_succ_le_zero _ (lo U u s _ f)
  · intro O m
    obtain ⟨U, u, s, F, c, cov⟩ := h.2 O m
    refine ⟨U, u, s, ?_⟩
    have eq : (⋃ i, F i) = F 0 := by ext; simp [Fin.exists_fin_one]
    rw [rim_univ, cov, eq]
    exact c 0

end Arms
