module

public import MayerRatios.Layers
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Ordered logarithmic sums and one-sided interval tests. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Error from passing to the running maximum in a weighted sum.
D is the nonnegative difference from that maximum. -/
theorem residual_bound (D y h : ℕ → ℝ) (N : ℕ) (h₀ : D 0 = 0)
    (hd : ∀ i, 0 ≤ D i) (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, y (i + 1) ≤ y i) :
    |(∑ i ∈ Finset.range N, (D (i + 1) - D i) * (y i * h i)) - D N * y N * h N| ≤
    ∑ i ∈ Finset.range N, D (i + 1) *
      (y i * |h i - h (i + 1)| + (y i - y (i + 1)) * |h (i + 1)|) := by
  have hs := Finset.sum_range_sub (fun i => D i * y i * h i) N
  simp only [h₀, zero_mul, sub_zero] at hs
  rw [← hs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [show (D (i + 1) - D i) * (y i * h i) -
      (D (i + 1) * y (i + 1) * h (i + 1) - D i * y i * h i) =
      D (i + 1) * (y i * (h i - h (i + 1)) + (y i - y (i + 1)) * h (i + 1)) by ring,
    abs_mul, abs_of_nonneg (hd _)]
  apply mul_le_mul_of_nonneg_left _ (hd _)
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hy _), abs_of_nonneg (sub_nonneg.mpr (hm _))]

private theorem kronecker_formula (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, a j) =
      c * n + n * (∑ j ∈ Finset.range n, (a j - c) / ((j : ℝ) + 1)) -
      ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range m, (a j - c) / ((j : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    linarith [mul_div_cancel₀ (a n - c) (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Convergence of the ordered logarithmic correction forces its centre
to be the Cesàro limit. -/
theorem weighted_to_mean (a : ℕ → ℝ) {L c : ℝ}
    (series : Tendsto (fun n => ∑ j ∈ Finset.range n, (a j - c) / ((j : ℝ) + 1))
      atTop (𝓝 L)) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 c) := by
  have h := (series.sub series.cesaro).const_add c
  rw [sub_self, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [kronecker_formula a c n]
  have h₀ : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Uniform control on every interval ending at n from convergence of
the means. In particular the one-sided violation divided by n tends to zero. -/
theorem interval_bound (a : ℕ → ℝ) {L : ℝ}
    (mean : Tendsto (fun n => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 L)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ m ≤ n,
      |(∑ j ∈ Finset.Ico m n, a j) - ((n : ℝ) - m) * L| ≤ δ * (n : ℝ) := by
  intro δ hδ
  have he : 0 < δ / 2 := by positivity
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (((Metric.tendsto_nhds.mp mean) _ he).and (eventually_gt_atTop 0))
  let err (i : ℕ) := (∑ j ∈ Finset.range i, a j) - i * L
  let cap := ∑ i ∈ Finset.range k, |err i|
  have hs : Tendsto (fun n : ℕ => δ / 2 * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop he
  filter_upwards [hs.eventually (eventually_ge_atTop cap)] with n hn
  have haux : ∀ m ≤ n, |err m| ≤ δ / 2 * n := by
    intro m hm
    rcases lt_or_ge m k with hmk | hmk
    · exact (Finset.single_le_sum (f := fun i => |err i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hmk)).trans hn
    obtain ⟨h₁, h₂⟩ := hk m hmk
    have hm' : 0 < (m : ℝ) := by exact_mod_cast h₂
    rw [Real.dist_eq, show (∑ j ∈ Finset.range m, a j) / (m : ℝ) - L =
      err m / m by unfold err; field_simp, abs_div, abs_of_pos hm',
      div_lt_iff₀ hm'] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast hm :
      (m : ℝ) ≤ n) he.le)
    exact h₁.le
  intro m hm
  rw [Finset.sum_Ico_eq_sub _ hm, show
      (∑ j ∈ Finset.range n, a j) - (∑ j ∈ Finset.range m, a j) -
        ((n : ℝ) - m) * L = err n - err m by unfold err; ring]
  linarith [abs_sub (err n) (err m), haux m hm, haux n le_rfl]

end

end MayerRatios
