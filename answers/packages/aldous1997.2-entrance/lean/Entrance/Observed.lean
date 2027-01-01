module

public import Entrance.Clock

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

/-- The service shift preserves convergence at every positive continuity point.
See `lem:shift-cdf`. -/
theorem shiftedCDF (s : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hs : 0 < s) (hq : ∀ n, 0 < q n) (hdiv : Tendsto q atTop atTop)
    (hmono : ∀ n, Monotone (F n)) (hc : ∀ u : ℝ, 0 < u → ContinuousAt p u)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    ∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u - s / q n)) atTop (𝓝 (p u)) := by
  intro u hu
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hv : ∀ᶠ v in 𝓝[<] u, 0 < v ∧ a < p v := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact (eventually_gt_nhds hu).and ((hc u hu).eventually (eventually_gt_nhds ha))
    obtain ⟨v, ⟨hv0, hvp⟩, hvu⟩ := (hv.and self_mem_nhdsWithin).exists
    have hs0 : Tendsto (fun n => s / q n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hdiv
    have huv : 0 < u - v := sub_pos.mpr hvu
    filter_upwards [(hobs v hv0).eventually (eventually_gt_nhds hvp),
      hs0.eventually (eventually_lt_nhds huv)] with n hn hn'
    exact hn.trans_le (hmono n (by linarith))
  · intro a ha
    filter_upwards [(hobs u hu).eventually (eventually_lt_nhds ha)] with n hn
    exact lt_of_le_of_lt (hmono n (sub_le_self u (div_pos hs (hq n)).le)) hn

variable {n : ℕ} {x : Fin n → ℝ} {q s K : ℝ} {F : ℝ → ℝ}

theorem scaledMoment (k : ℕ) (x : Fin n → ℝ) (q : ℝ) :
    ∑ i, (q*x i)^k = q^k * moment k x := by
  simp only [moment, mul_pow, mul_sum]

private theorem rowBounds (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s)
    (hclock : ClockFacts x q s K F) :
    Monotone F ∧ ∀ u : ℝ, 0 < u →
      F u ≤ massEvent x s (· ≤ u) ∧ 1 - F u ≤ massEvent x (s+q*u) (u < ·) := by
  obtain ⟨Ω, m, μ, hμ, a, e, hY, hF, htie, hdraw, _⟩ := hclock
  constructor
  · intro v w hvw
    rw [← hF, ← hF]
    exact measureReal_mono fun _ h => le_trans h hvw
  · intro u hu
    rw [← hF]
    apply queueBounds _ x Ω μ a _ s q hx hs hq hY _ hdraw u hu
    intro ω
    rw [add_sub_cancel]
    exact (queueCrossing n x q s (a ω) hx hq hs (htie ω)).1

private theorem rowScale (hn : 0 < n) (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : 0 < s)
    (hclock : ClockFacts x q s K F) {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hK : K < L^2*p) (h2 : p ≤ 1 - F (2 - s/q)) (h1 : p ≤ F (1 - s/q) - F (1/2 - s/q)) :
    |drift (fun i => q*x i) q 1| + size (fun i => q*x i) ≤ 10*s + (22*L)^2 := by
  obtain ⟨Ω, m, μ, hμ, a, e, hY, hF, htie, _, herr, hi, he⟩ := hclock
  let Y := fun ω => stopTime x q s (a ω) - s/q
  let D := fun ω => crossing x q (a ω)
  let E := fun u => {ω | Y ω ≤ u - s/q}
  have hE : ∀ u, MeasurableSet (E u) := fun _ => measurableSet_le hY measurable_const
  have hD : ∀ ω u, 0 < u → (s ≤ D ω u ↔ ω ∈ E u) := by
    intro ω u hu
    exact (queueCrossing n x q s (a ω) (fun i => (hx i).le) hq hs (htie ω)).2 u hu |>.trans
      (sub_le_sub_iff_right (s/q)).symm
  have hD2 : {ω | D ω 2 < s} = (E 2)ᶜ := by
    ext ω
    exact (not_le.symm.trans (not_congr (hD ω 2 (by norm_num))))
  have hD1 : {ω | s ≤ D ω 1 ∧ D ω (1/2) < s} = E 1 \ E (1/2) := by
    ext ω
    exact and_congr (hD ω 1 zero_lt_one)
      (not_le.symm.trans (not_congr (hD ω (1/2) (by norm_num))))
  have hsub : E (1/2) ⊆ E 1 :=
    fun _ hw => le_trans hw (sub_le_sub_right (show (1/2:ℝ) ≤ 1 by norm_num) (s/q))
  refine levelScale _ (fun i => q*x i) q s p K L Ω μ
    (fun ω => exploration x q (a ω)) D e (fun i => (mul_pos hq (hx i)).le)
    hs hp hL ?_ (fun _ _ hu => crossing_isLUB (fun i => (hx i).le) hq hu.le)
    herr hi ⟨he, hK⟩ ?_ ?_
  · exact sum_pos (fun i _ => mul_pos (mul_pos hq (hx i))
      (pow_pos (lt_min (mul_pos hq (hx i)) zero_lt_one) _)) ⟨⟨0, hn⟩, mem_univ _⟩
  · rw [hD2, probReal_compl_eq_one_sub (hE 2)]
    rw [← hF] at h2
    exact h2
  · rw [hD1, measureReal_sdiff hsub (hE _)]
    rw [← hF, ← hF] at h1
    exact h1

private theorem parameterBound (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) {M : ℝ}
    (hM : |drift (fun i => q*x i) q 1| + size (fun i => q*x i) ≤ M) :
    |residualDrift x q| + scaledCubic x q ≤ M + 2 * ((1+M)^2*M) := by
  let y := fun i => q*x i
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg hq.le (hx i)
  have hsize : 0 ≤ size y := sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
  change |drift y q 1| + size y ≤ M at hM
  have hsum := scaleBound _ y q M hy (by linarith [abs_nonneg (drift y q 1)])
  unfold residualDrift scaledCubic
  rw [← scaledMoment, ← scaledMoment, ← le_sub_iff_add_le, abs_le]
  have hd := abs_le.mp (show |drift y q 1| ≤ M by linarith)
  constructor <;> linarith

/-- The marking CDF yields escape, shifted crossing limits and bounded exploration parameters.
See `thm:compact-bounds`. -/
theorem compactBounds (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t K : ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hN : ∀ n, 0 < N n) (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hs : 0 < s)
    (hclock : ∀ n, ClockFacts (x n) (q n) s K (F n)) (hp : BrownianFacts s t p)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    Tendsto q atTop atTop ∧
      (∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u - s / q n)) atTop (𝓝 (p u))) ∧
      ScaleBounded N x q := by
  have hr := fun n => rowBounds (fun i => (hx n i).le) (hq n) hs (hclock n)
  have hdiv := escapeFromObservation (fun n => Fin (N n)) x s t q F p
    (fun n i => (hx n i).le) hs hq (fun n => (hr n).2) hobs hp.terminal hp.strip
  have hshift := shiftedCDF s q F p hs hq hdiv (fun n => (hr n).1) hp.continuousAt hobs
  refine ⟨hdiv, hshift, ?_⟩
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (sub_pos.mpr hp.survival) (sub_pos.mpr hp.gap))
  obtain ⟨hd2, hd1⟩ := lt_min_iff.mp hd'
  let L := |K|/d + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hd.le)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hK : K < L^2*d := by
    apply (div_lt_iff₀ hd).mp
    calc
      K/d ≤ |K|/d := div_le_div_of_nonneg_right (le_abs_self K) hd.le
      _ < L := lt_add_one _
      _ ≤ L^2 := by nlinarith
  let M := 10*s + (22*L)^2
  refine ⟨M + 2 * ((1+M)^2*M), ?_⟩
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub (hshift 2 (by norm_num))
  have h1 := (hshift 1 zero_lt_one).sub (hshift (1/2) (by norm_num))
  filter_upwards [h2.eventually (eventually_gt_nhds hd2),
    h1.eventually (eventually_gt_nhds hd1)] with n hn2 hn1
  exact parameterBound (fun i => (hx n i).le) (hq n)
    (rowScale (hN n) (hx n) (hq n) hs (hclock n) hd hL' hK hn2.le hn1.le)

end Entrance
