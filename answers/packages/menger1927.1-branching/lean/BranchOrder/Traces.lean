module

public import BranchOrder.Selection

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


open Cardinal Metric OpenPartialHomeomorph

variable {B : Set (ℝ × ℝ)}

/-- A closed uncountable domain contains a compact Cantor set.
Its image has the same cardinality and is closed in the plane. -/
theorem Bernstein.pullback (h : Bernstein B) {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (c : Continuous f) (inj : Injective f) : Bernstein (f ⁻¹' B) := by
  intro s cl big
  obtain ⟨g, sub, c', inj'⟩ := cl.exists_nat_bool_injection_of_not_countable big
  have large : ¬ (range (f ∘ g)).Countable := by
    intro hc
    have bound := mk_le_aleph0_iff.mpr hc.to_subtype
    rw [mk_range_eq _ (inj.comp inj'), mk_arrow, lift_id, mk_bool, mk_nat, lift_id, two_power_aleph0] at bound
    exact aleph0_lt_continuum.not_ge bound
  obtain ⟨⟨_, ⟨x, rfl⟩, hx⟩, _, ⟨y, rfl⟩, hy⟩ :=
    h _ (isCompact_range (c.comp c')).isClosed large
  exact ⟨⟨g x, sub (mem_range_self x), hx⟩, g y, sub (mem_range_self y), hy⟩

theorem Bernstein.ball (h : Bernstein B) (x : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ f : (ℝ × ℝ) → (ℝ × ℝ), Continuous f ∧ range f = Metric.ball x r ∧ Bernstein (f ⁻¹' B) := by
  refine ⟨univBall x r, continuous_univBall x r, ?_, h.pullback (continuous_univBall x r) ?_⟩
  · simpa only [univBall_source, image_univ, univBall_target x hr] using
      (univBall x r).image_source_eq_target
  · simpa only [univBall_source, injOn_univ] using (univBall x r).injOn

theorem Bernstein.dense (h : Bernstein B) : Dense B := by
  rw [dense_iff_inter_open]
  rintro s op ⟨x, hx⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨f, _, e, hb⟩ := h.ball x hr
  obtain ⟨y, _, hy⟩ := (hb univ isClosed_univ not_countable_univ).1
  exact ⟨f y, sub (e ▸ mem_range_self y), hy⟩

/-- Every open set containing the color omits only countably many points.
Such an open set is connected since the ambient dimension exceeds one. -/
theorem Bernstein.connected (h : Bernstein B) : IsConnected B := by
  refine ⟨h.dense.nonempty, ?_⟩
  rintro u v ou ov sub ⟨x, _, xu⟩ ⟨y, _, yv⟩
  have small : (u ∪ v)ᶜ.Countable := by
    by_contra big
    obtain ⟨a, out, ha⟩ := (h _ (ou.union ov).isClosed_compl big).1
    exact out (sub ha)
  have conn := small.isConnected_compl_of_one_lt_rank (by simp [one_add_one_eq_two])
  rw [compl_compl] at conn
  obtain ⟨a, _, both⟩ := conn.2 u v ou ov (Subset.refl _)
    ⟨x, Or.inl xu, xu⟩ ⟨y, Or.inr yv, yv⟩
  rw [inter_comm]
  exact dense_iff_inter_open.mp h.dense _ (ou.inter ov) ⟨a, both⟩

/-- A planar Bernstein set is connected and locally connected with countable compact subsets. See `lem:traces`. -/
theorem traces {B : Set (ℝ × ℝ)} (h : Bernstein B) :
    Nontrivial B ∧ ConnectedSpace B ∧ LocallyConnectedSpace B ∧
      ∀ K : Set B, IsCompact K → K.Countable := by
  refine ⟨?_, isConnected_iff_connectedSpace.mp h.connected, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.dense.nonempty
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨a, out, ha⟩ := dense_iff_inter_open.mp h.dense _ (isOpen_compl_singleton (x := x))
      ⟨y, hy⟩
    exact ⟨⟨⟨a, ha⟩, ⟨x, hx⟩, fun e => out (congrArg Subtype.val e)⟩⟩
  · rw [locallyConnectedSpace_iff_connected_subsets]
    intro x U hU
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball x r, ball_mem_nhds x hr, ?_, sub⟩
    obtain ⟨f, cf, ran, hb⟩ := h.ball x.val hr
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    change IsPreconnected (Subtype.val '' ((Subtype.val : B → _) ⁻¹' Metric.ball x.val r))
    rw [image_preimage_eq_inter_range, Subtype.range_coe, ← ran, ← image_preimage_eq_range_inter]
    exact (hb.connected.image f cf.continuousOn).2
  · intro K kc
    have small : (Subtype.val '' K).Countable := by
      by_contra big
      obtain ⟨_, ⟨x, _, rfl⟩, out⟩ := (h _ (kc.image continuous_subtypeVal).isClosed big).2
      exact out x.2
    exact (small.preimage Subtype.val_injective).mono (subset_preimage_image _ _)

end BranchOrder
