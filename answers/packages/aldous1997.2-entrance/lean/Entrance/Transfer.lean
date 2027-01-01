module

public import Entrance.Components

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Marking

private def ramp (a b z : ℝ) := max (1 - max ((z-a)/(b-a)) 0) 0

private theorem ramp_bound (a b z : ℝ) : ramp a b z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (le_max_right _ _)) zero_le_one⟩

private theorem ramp_left {a b z : ℝ} (h : a < b) (hz : z ≤ a) : ramp a b z = 1 := by
  have ht := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr h.le)
  rw [ramp, max_eq_right ht, sub_zero, max_eq_left zero_le_one]

private theorem ramp_right {a b z : ℝ} (h : a < b) (hz : b ≤ z) : ramp a b z = 0 := by
  have ht : 1 ≤ (z-a)/(b-a) := (one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right hz _)
  exact max_eq_right (sub_nonpos.mpr (ht.trans (le_max_left _ _)))

private theorem ramp_lip {a b : ℝ} (h : a < b) (u v : ℝ) :
    |ramp a b u - ramp a b v| ≤ (b-a)⁻¹ * |u-v| := by
  unfold ramp
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (sub_pos.mpr h),
    abs_sub_comm v, div_eq_inv_mul]

private def expectation (A : GraphArray) (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ G, A.ν n G * markKernel s f (masses (A.x n) G)

private theorem draw_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : 0 < s) (M : Finset (Fin n)) : 0 ≤ draw x s M := by
  unfold draw
  exact mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos hs (hx i)).le))) (prod_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem expected (A : GraphArray) (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    expectation A s f n =
      ∑ z : SimpleGraph (Fin (A.N n)) × Finset (Fin (A.N n)),
        (A.ν n z.1 * draw (A.x n) s z.2) * f (∑ i ∈ reached z.1 z.2, A.x n i) := by
  rw [expectation, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro G _
  rw [← markComponents _ _ _ G f (fun i => (A.pos n i).le), mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

private theorem ramp_sandwich (A : GraphArray) {s a b : ℝ} (hs : 0 < s) (h : a < b) (n : ℕ) :
    A.observation s n a ≤ expectation A s (ramp a b) n ∧
    expectation A s (ramp a b) n ≤ A.observation s n b := by
  rw [expected]
  unfold GraphArray.observation graphCDF markedLaw
  constructor
  · apply sum_le_sum
    intro z _
    have hp := mul_nonneg ((A.edges n).1 z.1) (draw_nonneg (A.pos n) hs z.2)
    split
    · next hz => rw [ramp_left h hz, mul_one]
    · exact mul_nonneg hp (ramp_bound _ _ _).1
  · apply sum_le_sum
    intro z _
    have hp := mul_nonneg ((A.edges n).1 z.1) (draw_nonneg (A.pos n) hs z.2)
    split
    · exact mul_le_of_le_one_right hp (ramp_bound _ _ _).2
    · next hz => rw [ramp_right h (le_of_not_ge hz), mul_zero]

private theorem common_ramp {A B : GraphArray} {μ : @Measure MassSpace (borel MassSpace)}
    {s a b : ℝ} (hs : 0 < s) (h : a < b) (hA : MassLimit A μ) (hB : MassLimit B μ) :
    ∃ r, Tendsto (expectation A s (ramp a b)) atTop (𝓝 r) ∧
      Tendsto (expectation B s (ramp a b)) atTop (𝓝 r) := by
  obtain ⟨hlim, _, hc⟩ := markContinuity s _ _ hs (inv_nonneg.mpr (sub_nonneg.mpr h.le))
    (ramp_lip h)
  have hb : ∃ C, ∀ z, |markKernel s (ramp a b) z| ≤ C := by
    refine ⟨1, fun z => le_of_tendsto' (hlim z).abs ?_⟩
    intro m
    exact bounded hs (fun i => abs_nonneg (z i)) (fun u => by
      obtain ⟨hu, hu'⟩ := ramp_bound a b u
      rwa [abs_of_nonneg hu]) (range m)
  exact ⟨_, hA _ hc hb, hB _ hc hb⟩

end Marking

open Marking

/-- A common weak mass limit transfers the marking CDF at positive continuity points.
See `lem:mass-transfer`. -/
theorem massTransfer (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hp : ∀ u, 0 < u → ContinuousAt p u)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u)) := by
  intro u hu
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have he : ∀ᶠ a in 𝓝[<] u, 0 < a ∧ y < p a := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact (eventually_gt_nhds hu).and ((hp u hu).eventually (eventually_gt_nhds hy))
    obtain ⟨a, ⟨ha, hay⟩, hau⟩ := (he.and self_mem_nhdsWithin).exists
    have hao : a < u := hau
    obtain ⟨r, hr, hr'⟩ := common_ramp hs hao hA hB
    have hpr := le_of_tendsto_of_tendsto' (href a ha) hr'
      (fun n => (ramp_sandwich B hs hao n).1)
    filter_upwards [hr.eventually (eventually_gt_nhds (hay.trans_le hpr))] with n hn
    exact hn.trans_le (ramp_sandwich A hs hao n).2
  · intro y hy
    have he : ∀ᶠ b in 𝓝[>] u, p b < y :=
      ((hp u hu).eventually (eventually_lt_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hby, hub⟩ := (he.and self_mem_nhdsWithin).exists
    have hbo : u < b := hub
    obtain ⟨r, hr, hr'⟩ := common_ramp hs hbo hA hB
    have hrp := le_of_tendsto_of_tendsto' hr' (href b (hu.trans hbo))
      (fun n => (ramp_sandwich B hs hbo n).2)
    filter_upwards [hr.eventually (eventually_lt_nhds (hrp.trans_lt hby))] with n hn
    exact lt_of_le_of_lt (ramp_sandwich A hs hbo n).1 hn

end Entrance
