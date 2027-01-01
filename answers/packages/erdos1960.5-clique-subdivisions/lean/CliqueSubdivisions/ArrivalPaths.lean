module

public import CliqueSubdivisions.J1Grid
public import CliqueSubdivisions.J1Exponential
public import CliqueSubdivisions.J1Mesh
public import CliqueSubdivisions.J1Path
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

open MeasureTheory Exponential

variable {r : ℕ} (D : Fin r → ℕ) (T : ℝ)

private def sample (k : ℕ) (ω : Ω) (i : Fin (k+1)) (a : Fin r) :=
  count (D a) (mesh T k i) ω

private theorem onGrid (hc : ∀ d, Measurable (fun p : ℝ × Ω => count d p.1 p.2))
    (k : ℕ) (E : (Fin (k+1) → Fin r → ℕ) → Prop) :
    MeasurableSet {ω | E (sample D T k ω)} := by
  have h : Measurable (sample D T k) :=
    Measurable.of_eval fun i => Measurable.of_eval fun a =>
      (hc (D a)).comp (measurable_const.prodMk measurable_id)
  exact h ((Set.to_countable {z | E z}).measurableSet)

private def exceptional (k : ℕ) : Set Ω :=
  {ω | ¬Fine T k (sample D T k ω)} ∪ toMeasurable law {ω | ¬Exponential.Regular T ω}

private theorem mesh_error (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (hT : 0 < T)
    (hc : ∀ d, Measurable (fun p : ℝ × Ω => count d p.1 p.2))
    (hr : ∀ᵐ ω ∂law, Exponential.Regular T ω) :
    Tendsto (fun k => law.real (exceptional D T k)) atTop (𝓝 0) := by
  have hm k : MeasurableSet (exceptional D T k) :=
    (onGrid D T hc k (fun z => ¬Fine T k z)).union (measurableSet_toMeasurable ..)
  have hm' : ∀ᵐ ω ∂law, ω ∉ toMeasurable law {ω | ¬Exponential.Regular T ω} := by
    simp only [ae_iff, not_not, Set.ofPred_mem_eq, measure_toMeasurable]
    exact ae_iff.mp hr
  let f (k : ℕ) := (exceptional D T k).indicator (1 : Ω → ℝ)
  have hj := tendsto_integral_of_dominated_convergence (μ := law) (F := f) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun k => (measurable_one.indicator (hm k)).aestronglyMeasurable)
    (integrable_const _) (by
      intro k
      filter_upwards with ω
      by_cases h : ω ∈ exceptional D T k <;> simp [f,h]) (by
      filter_upwards [hr, hm'] with ω h ho
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_fine hT h hD hd] with k hk
      exact (Set.indicator_of_notMem (by exact fun he => he.elim (fun hx => hx hk) ho :
        ω ∉ exceptional D T k) (1 : Ω → ℝ)).symm)
  simpa only [f, integral_indicator_one (hm _), integral_zero] using hj

/-- A single grid suffices for all events on the orderings. Matching the grid
gives the time change off a measurable set of vanishing probability. -/
theorem joint_paths_of_grid (hr : 0 < r) (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (hT : 0 < T)
    (hc : ∀ d, Measurable (fun p : ℝ × Ω => count d p.1 p.2))
    (hreg : ∀ᵐ ω ∂law, Exponential.Regular T ω)
    (hX : ∀ {m : ℕ} (d : Fin (m+1) → ℕ) (u : Fin (m+1) → ℝ), Schedule d u →
      ∀ E : (Fin (m+1) → ℕ) → Prop, law.real {ω | E (fun i => count (d i) (u i) ω)} =
        arrivalMass d (increments d u) E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Ordering n → Prop, ∃ S : Set Ω, MeasurableSet S ∧
      prob uniformOrder E ≤ law.real S + ε ∧
      ∀ ω ∈ S, ∃ π, E π ∧ Matches T ε (graphPath D π) (fun t a => count (D a) t ω) := by
  have hs := (mesh_small T).eventually (gt_mem_nhds hε)
  have ht := (mesh_error D T hD hd hT hc hreg).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨k,hk,hb⟩ := (hs.and ht).exists
  have him := grid_tv D (mesh T k) hr (Nat.succ_pos _) hD hd (mesh_strict hT k)
    (mesh_pos hT k) law count hX _ (half_pos hε)
  filter_upwards [him] with n hn
  intro E
  let A (z : Fin (k+1) → Fin r → ℕ) := ∃ π, E π ∧ traceGrid D (mesh T k) π = z
  let B := {ω | A (sample D T k ω)}
  let S := B \ exceptional D T k
  have hm : MeasurableSet (exceptional D T k) :=
    (onGrid D T hc k (fun z => ¬Fine T k z)).union (measurableSet_toMeasurable ..)
  refine ⟨S, (onGrid D T hc k A).diff hm, ?_, ?_⟩
  · have hA : prob uniformOrder E ≤ prob uniformOrder
        (fun π : Ordering n => A (traceGrid D (mesh T k) π)) :=
      prob_mono uniform_nonneg fun π he => ⟨π,he,rfl⟩
    have hB : law.real B ≤ law.real S + law.real (exceptional D T k) := by
      refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
      intro ω hw
      by_cases he : ω ∈ exceptional D T k
      · exact Or.inr he
      exact Or.inl ⟨hw,he⟩
    have hz := (abs_le.mp (hn A)).2
    change prob uniformOrder (fun π : Ordering n => A (traceGrid D (mesh T k) π)) -
        law.real B ≤ ε/2 at hz
    linarith only [hA,hB,hz,hb]
  rintro ω ⟨⟨π,he,hp⟩,ho⟩
  have ha : Exponential.Regular T ω := by
    by_contra hn
    exact ho (Or.inr (subset_toMeasurable law _ hn))
  exact ⟨π,he,match_mesh hT hk.le (graph_regular D π) (regular_count ha hd)
    (fun i => congrFun hp i) (of_not_not fun nh => ho (Or.inl nh))⟩

lemma lag_le {d b : ℕ} {t : ℝ} {ω : Ω} (h : Exponential.Regular T ω)
    (hd : 4 ≤ d) (ht : 0 < t) : lag d b ω ≤ t ↔ Γ d b ω ≤ intensity d t := by
  have hg : 0 ≤ Γ d b ω := by simpa [Γ] using (h.strict d).monotone (Nat.zero_le b)
  have hp : 0 < (d:ℝ) := by exact_mod_cast show 0 < d by omega
  have hf : 0 < (d.factorial:ℝ) := by exact_mod_cast d.factorial_pos
  rw [lag, div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm t,
    Real.rpow_inv_le_iff_of_pos (mul_nonneg hf.le hg) (by positivity) hp,
    Real.rpow_natCast, intensity, max_eq_left ht.le, le_div_iff₀ hf, mul_comm _ (d.factorial:ℝ)]

/-- Joint first-step law expressed through independent exponential streams. -/
theorem gamma_of_clocks {m : ℕ} (d : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ)
    (h : Schedule d t) (u : ℕ → Fin (m+1) → ℝ)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (t i)))
    {v : Fin (m+1) → ℕ} (H : ∀ i, SimpleGraph (Fin (v i)))
    (hH : ∀ i j, 2 ≤ deg (H i) j) (hd : ∀ i j, deg (H i) j ≤ d i)
    (hb : ∀ i, 0 < demand (H i) (d i))
    (hreg : ∀ᵐ ω ∂law, Exponential.Regular 0 ω)
    (hcl : ∀ b : Fin (m+1) → ℕ, law.real {ω | ∀ i, Γ (d i) (b i) ω ≤ intensity (d i) (t i)} =
      arrivalMass d (increments d t) (fun z => ∀ i, b i ≤ z i)) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ i, byTime (d i) (occurs (H i)) π (u n i))) atTop
        (𝓝 (law.real {ω | ∀ i, lag (d i) (demand (H i) (d i)) ω ≤ t i})) := by
  have ht := joint_subdivisions d t h u hu H hH hd hb
  rw [←hcl (fun i => demand (H i) (d i))] at ht
  have he : {ω | ∀ i, lag (d i) (demand (H i) (d i)) ω ≤ t i} =ᵐ[law]
      {ω | ∀ i, Γ (d i) (demand (H i) (d i)) ω ≤ intensity (d i) (t i)} := by
    filter_upwards [hreg] with ω ho
    exact forall_congr' fun i => lag_le 0 ho (h.valid i) (h.positive i)
  rwa [measureReal_congr he]

private def extendNegative (φ : ℝ ≃o ℝ) (h : φ 0 = 0) : ℝ ≃o ℝ where
  toFun u := if 0 ≤ u then φ u else u
  invFun u := if 0 ≤ u then φ.symm u else u
  left_inv u := by
    by_cases hu : 0 ≤ u
    · have hl : 0 ≤ φ u := h ▸ φ.monotone hu
      simp only [ite_eq_left hu, ite_eq_left hl, OrderIso.symm_apply_apply]
    simp only [ite_eq_right hu]
  right_inv u := by
    by_cases hu : 0 ≤ u
    · have hl : 0 ≤ φ.symm u := φ.le_symm_apply.mpr (h.le.trans hu)
      simp only [ite_eq_left hu, ite_eq_left hl, OrderIso.apply_symm_apply]
    simp only [ite_eq_right hu]
  map_rel_iff' := by
    intro x y
    change (if 0 ≤ x then φ x else x) ≤ (if 0 ≤ y then φ y else y) ↔ x ≤ y
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp only [ite_eq_left hx, ite_eq_left hy, OrderIso.le_iff_le]
    · have hl : 0 ≤ φ x := h ▸ φ.monotone hx
      simp only [ite_eq_left hx, ite_eq_right hy, not_le.mpr ((not_le.mp hy).trans_le hl),
        not_le.mpr ((not_le.mp hy).trans_le hx)]
    · have hl : 0 ≤ φ y := h ▸ φ.monotone hy
      simp only [ite_eq_right hx, ite_eq_left hy, (le_of_not_ge hx).trans hl,
        (le_of_not_ge hx).trans hy]
    · simp only [ite_eq_right hx, ite_eq_right hy]

/-- Matching on the whole past up to T. In particular, restrictions to
any interval from a nonpositive time to T have the same error bound. -/
theorem paths_through (hr : 0 < r) (hD : StrictMono D) (hd : ∀ a, 4 ≤ D a) (hT : 0 < T)
    (hc : ∀ d, Measurable (fun p : ℝ × Ω => count d p.1 p.2))
    (hreg : ∀ᵐ ω ∂law, Exponential.Regular T ω)
    (hX : ∀ {m : ℕ} (d : Fin (m+1) → ℕ) (u : Fin (m+1) → ℝ), Schedule d u →
      ∀ E : (Fin (m+1) → ℕ) → Prop, law.real {ω | E (fun i => count (d i) (u i) ω)} =
        arrivalMass d (increments d u) E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Ordering n → Prop, ∃ S : Set Ω, MeasurableSet S ∧
      prob uniformOrder E ≤ law.real S + ε ∧
      ∀ ω ∈ S, ∃ π, E π ∧ ∃ φ : ℝ ≃o ℝ, (∀ t ≤ 0, φ t = t) ∧ φ T = T ∧
        ∀ t ≤ T, |φ t - t| ≤ ε ∧ ∀ i, graphPath D π t i = count (D i) (φ t) ω := by
  filter_upwards [joint_paths_of_grid D T hr hD hd hT hc hreg hX ε hε] with n hn
  intro E
  obtain ⟨S,hm,hp,hw⟩ := hn E
  let B := toMeasurable law {ω | ¬Exponential.Regular T ω}
  have hB : law B = 0 := by rw [show B = _ from rfl, measure_toMeasurable]; exact ae_iff.mp hreg
  have he : S \ B =ᵐ[law] S := by
    have hn : ∀ᵐ ω ∂law, ω ∉ B := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hB
    filter_upwards [hn] with ω h
    simp [h]
  refine ⟨S \ B,hm.diff (measurableSet_toMeasurable ..),by rwa [measureReal_congr he],?_⟩
  rintro ω ⟨hs, hb⟩
  obtain ⟨π,he,φ,h,ht,hφ⟩ := hw ω hs
  have hr' : Exponential.Regular T ω := of_not_not fun hn =>
    hb (subset_toMeasurable law _ hn)
  let ψ := extendNegative φ h
  have ho (t) (ht : t ≤ (0:ℝ)) : ψ t = t := by
    change (if 0 ≤ t then φ t else t) = t
    rcases ht.eq_or_lt with rfl|hl
    · simp [h]
    rw [ite_eq_right (not_le.mpr hl)]
  have hpos (t) (ht : 0 ≤ t) : ψ t = φ t := ite_eq_left ht
  refine ⟨π,he,ψ,ho,(hpos T hT.le).trans ht,?_⟩
  intro t htt
  rcases le_total 0 t with hl|hl
  · rw [hpos t hl]
    exact ⟨(hφ t ⟨hl,htt⟩).1,congrFun (hφ t ⟨hl,htt⟩).2⟩
  rw [ho t hl,sub_self,abs_zero]
  refine ⟨hε.le,?_⟩
  intro i
  have hz := (hr'.paths _ (hd i)).origin.1
  have hz' : graphPath D π 0 i = 0 :=
    (congrFun (hφ 0 ⟨le_rfl,hT.le⟩).2 i).trans (by rw [h]; exact hz)
  exact (Nat.eq_zero_of_le_zero (((graph_regular D π).1 hl i).trans_eq hz')).trans
    (Nat.eq_zero_of_le_zero (((hr'.paths _ (hd i)).mono hl).trans_eq hz)).symm

end Arrival
end CliqueSubdivisions
