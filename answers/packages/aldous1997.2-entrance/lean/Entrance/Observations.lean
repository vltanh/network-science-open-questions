module

public import Entrance.Port

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

open Fluctuation

private theorem rational_crossing {n : ℕ} {x a : Row n} {q u : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hu : 0 < u) (r : ℝ) :
    r < crossing x q a u ↔
      ∃ t : ℚ, (t:ℝ) ∈ Set.Icc 0 u ∧ r < -exploration x q a t := by
  rw [lt_isLUB_iff (crossing_isLUB hx hq hu.le)]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hr⟩
    rcases hw.1.eq_or_lt with he | hw0
    · subst w
      exact ⟨0, by simpa using hu.le, by simpa using hr⟩
    let y := fun i => q*x i
    have hb : max 0 ((r + work y a w)/q) < w := by
      refine max_lt hw0 ((div_lt_iff₀ hq).mpr ?_)
      change r < -(work y a w - q*w) at hr
      linarith
    obtain ⟨t, ht, htw⟩ := exists_rat_btwn hb
    obtain ⟨ht0, htr⟩ := max_lt_iff.mp ht
    refine ⟨t, ⟨ht0.le, htw.le.trans hw.2⟩, ?_⟩
    have hsub : marked a t ⊆ marked a w :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans htw.le⟩
    have hle : work y a t ≤ work y a w :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg hq.le (hx i)
    change r < -(work y a t - q*t)
    linarith [(div_lt_iff₀ hq).mp htr]
  · rintro ⟨t, ht, hr⟩
    exact ⟨_, ⟨t, ht, rfl⟩, hr⟩

private theorem measurable_crossing {n : ℕ} {x : Row n} {q u : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hu : 0 < u) :
    Measurable (fun a => crossing x q a u) := by
  apply measurable_of_Ioi
  intro r
  have he : (fun a => crossing x q a u) ⁻¹' Set.Ioi r =
      {a | ∃ t : ℚ, (t:ℝ) ∈ Set.Icc 0 u ∧ r < -exploration x q a t} :=
    Set.ext fun _ => rational_crossing hx hq hu r
  rw [he, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro t
  rw [Set.ofPred_and]
  apply (MeasurableSet.const _).inter
  have hm : Measurable (fun a => work (fun i => q*x i) a t) :=
    measurable_work _ (a := id) (fun i => measurable_pi_apply i) measurable_const
  exact measurableSet_lt measurable_const (hm.sub measurable_const).neg

private theorem product_crossing {n : ℕ} {x : Row n} {q s u : ℝ}
    {ν : SimpleGraph (Fin n) → ℝ} (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : 0 < s)
    (hu : 0 < u) (hν : EdgeLaw x q ν) :
    (clocks (fun i => q*x i)).real {a | s ≤ crossing x q a u} = graphCDF x s ν (u-s/q) := by
  let y := fun i => q*x i
  have hy : ∀ i, 0 < y i := fun i => mul_pos hq (hx i)
  let μ := clocks y
  let : IsProbabilityMeasure μ := is_prob hy
  let a : Row n → Row n := fun ω => if avoidsEnds x q s ω then ω else 0
  have hgood : MeasurableSet {ω | avoidsEnds x q s ω} := by
    unfold avoidsEnds
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  have hm : Measurable a := Measurable.ite hgood measurable_id measurable_const
  have hae : a =ᵐ[μ] id := by
    filter_upwards [service_ties_null hx hq s] with ω hω
    exact ite_eq_left hω
  have ht : ∀ ω, avoidsEnds x q s (a ω) := by
    intro ω
    unfold a
    split
    · assumption
    · intro i S
      exact (div_pos (add_pos_of_pos_of_nonneg hs (sum_nonneg fun j _ => (hy j).le)) hq).ne
  have hclock : ClockLaw x q μ a := by
    refine ⟨fun i => (measurable_pi_apply i).comp hm, ?_⟩
    intro D w hw
    rw [← joint_survival hy D w hw]
    apply measureReal_congr
    filter_upwards [hae] with ω hω
    simp only [hω, id_eq]
  have hx' := fun i => (hx i).le
  rw [← graphQueue n x q s ν _ μ a hx' hq hs hν hclock ht]
  apply measureReal_congr
  filter_upwards [hae] with ω hω
  rw [sub_le_sub_iff_right, ← (queueCrossing n x q s (a ω) hx' hq hs (ht ω)).2 u hu, hω]
  rfl

/-- The supremum law from the product of exponential clocks gives the observed CDF.
See `lem:supremum-cdf`. -/
theorem supremumCDF (A : GraphArray) (n : ℕ) (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    IsProbabilityMeasure (A.supremumLaw n u) ∧
      (A.supremumLaw n u).real (Set.Ici s) = A.observation s n (u-s/A.q n) := by
  let : IsProbabilityMeasure (clocks (fun i => A.q n * A.x n i)) :=
    is_prob (fun i => mul_pos (A.rate n) (A.pos n i))
  have h := measurable_crossing (fun i => (A.pos n i).le) (A.rate n) hu
  refine ⟨map_prob h, ?_⟩
  rw [GraphArray.supremumLaw, real_map h measurableSet_Ici]
  exact product_crossing (A.pos n) (A.rate n) hs hu (A.edges n)

theorem passage_of_law {A : GraphArray} {ρ : ℕ → ℕ} {s u : ℝ} (hs : 0 < s)
    (hu : 0 < u) {L : Measure ℝ} (hL : IsProbabilityMeasure L)
    (hw : WeakReal (fun k => A.supremumLaw (ρ k) u) L) :
    (∀ v < L.real (Set.Ioi s), ∀ᶠ k in atTop, v ≤ A.observation s (ρ k) (u-s/A.q (ρ k))) ∧
    (∀ v > L.real (Set.Ici s), ∀ᶠ k in atTop, A.observation s (ρ k) (u-s/A.q (ρ k)) ≤ v) := by
  have h := fun k => supremumCDF A (ρ k) s u hs hu
  obtain ⟨hl, hh⟩ := weakCrossing _ L s (fun k => (h k).1) hL hw
  constructor
  · intro v hv
    filter_upwards [hl v hv] with k hk
    let : IsProbabilityMeasure (A.supremumLaw (ρ k) u) := (h k).1
    rw [← (h k).2]
    exact hk.trans (measureReal_mono Set.Ioi_subset_Ici_self)
  · intro v hv
    filter_upwards [hh v hv] with k hk
    rwa [← (h k).2]

private theorem obs_mono (A : GraphArray) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Monotone (A.observation s n) := by
  intro u v huv
  unfold GraphArray.observation graphCDF markedLaw
  apply sum_le_sum
  intro z _
  have hn : 0 ≤ draw (A.x n) s z.2 := by
    unfold draw
    exact mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hs (A.pos n i)).le)))
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' (h.trans huv))
  · exact mul_nonneg ((A.edges n).1 _) hn
  · exact le_rfl

/-- Reference supremum convergence at a continuity level gives convergence of the marked mass.
See `lem:reference-observation`. -/
theorem referenceObservation (A : GraphArray) (s : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hc : ∀ u, 0 < u → ContinuousAt p u) (hr : ReferenceSuprema A s p) :
    ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u)) := by
  intro u hu
  obtain ⟨hdiv, hr⟩ := hr
  have hf := fun n => obs_mono A hs n
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨L, hL, hw, hlo, _⟩ := hr u hu
    obtain ⟨z, hz, hz'⟩ := exists_between hy
    have h := (passage_of_law (A := A) (ρ := id) hs hu hL hw).1 z (by rwa [hlo])
    filter_upwards [h] with n hn
    exact hz.trans_le (hn.trans (hf n (sub_le_self _ (div_pos hs (A.rate n)).le)))
  · intro y hy
    have he : ∀ᶠ v in 𝓝[>] u, p v < y :=
      ((hc u hu).eventually (eventually_lt_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨v, hv, huv⟩ := (he.and self_mem_nhdsWithin).exists
    have hv' : 0 < v := hu.trans huv
    obtain ⟨L, hL, hw, _, hhi⟩ := hr v hv'
    obtain ⟨z, hz, hz'⟩ := exists_between hv
    have h := (passage_of_law (A := A) (ρ := id) hs hv' hL hw).2 z (by rwa [hhi])
    have h0 : Tendsto (fun n => s / A.q n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hdiv
    have hpos : 0 < v - u := sub_pos.mpr huv
    filter_upwards [h, h0.eventually (eventually_lt_nhds hpos)] with n hn hn'
    have hle : u ≤ v - s / A.q n := by linarith
    exact lt_of_le_of_lt ((hf n hle).trans hn) hz'

end Entrance
