module

public import MayerRatios.Boundary
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace MayerRatios

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace Negative

private lemma pressure_inside {u : ℕ → ℝ} {r x : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hx : 0 ≤ x) (hr : x ≤ r)
    (hs : Summable (fun n => u n * r^(n+1) / (n+1:ℝ))) :
    Summable (fun n => u n * x^(n+1) / (n+1:ℝ)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro n
    exact div_nonneg (mul_nonneg (hu n) (pow_nonneg hx _)) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr _) (hu _)) (by positivity)

/-- Writing G=U/(2+xU) removes the apparent singularity in w/x at zero. -/
private lemma lambert_slope {U : ℝ → ℝ} {t a : ℝ} (ht : 0 ≤ t) (hu : 0 < U t)
    (hd : HasDerivAt U a t) (ha : (U t)^2 + t*(U t)^3/4 ≤ a) :
    let G := fun y => U y / (2+y*U y)
    ∃ b, HasDerivAt G b t ∧ 0 ≤ b * (1-t*G t) - (G t)^2 := by
  intro G
  have hp : 0 < 2+t*U t := by positivity
  refine ⟨_,hd.div ((hasDerivAt_const t 2).add ((hasDerivAt_id' t).mul hd)) hp.ne', ?_⟩
  dsimp only [G,Pi.mul_apply]
  field_simp
  linarith

private lemma weighted_mono {U : ℝ → ℝ} {r : ℝ}
    (hu : ∀ t ∈ Set.Ico 0 r, 0 < U t)
    (hd : ∀ t ∈ Set.Ico 0 r, ∃ a, HasDerivAt U a t ∧ (U t)^2 + t*(U t)^3/4 ≤ a) :
    let G := fun y => U y / (2+y*U y)
    MonotoneOn (fun y => G y * Real.exp (1-y*G y)) (Set.Ico 0 r) := by
  intro G
  have h : AntitoneOn (fun y => -(G y * Real.exp (1-y*G y))) (Set.Ico 0 r) := by
    refine decreasing _ ?_
    intro t ht
    obtain ⟨a,hda,ha⟩ := hd t ht
    obtain ⟨b,hdb,hb⟩ := lambert_slope ht.1 (hu t ht) hda ha
    refine ⟨_,?_,(hdb.mul ((((hasDerivAt_id' t).mul hdb).const_sub 1).exp)).neg⟩
    simp only [Pi.mul_apply]
    linarith only [mul_nonneg (Real.exp_pos (1-t*G t)).le hb]
  exact fun _ ha _ hb hab => neg_le_neg_iff.mp (h ha hb hab)

private lemma weighted_end {U : ℝ → ℝ} {r : ℝ}
    (hu : ∀ t ∈ Set.Ico 0 r, 0 < U t)
    (hd : ∀ t ∈ Set.Ico 0 r, ∃ a, HasDerivAt U a t ∧ (U t)^2 + t*(U t)^3/4 ≤ a)
    {x : ℝ} (hx : x ∈ Set.Ico 0 r) :
    let w := x * U x / (2+x*U x)
    w * Real.exp (1-w) ≤ x * r⁻¹ := by
  let G := fun y => U y / (2+y*U y)
  let F := fun y => G y * Real.exp (1-y*G y)
  have hm : MonotoneOn F (Set.Ico 0 r) := weighted_mono hu hd
  have fb (y : ℝ) : y * F y ≤ 1 := by
    unfold F
    rw [← mul_assoc, show (1:ℝ)-y*G y = -(y*G y-1) by ring,Real.exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    simpa using Real.add_one_le_exp (y*G y-1)
  have hr : 0 < r := hx.1.trans_lt hx.2
  have b : F x ≤ r⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hr, mul_comm]
    have tend : Tendsto (fun y => y * F x) (𝓝[<] r) (𝓝 (r * F x)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    refine le_of_tendsto tend ?_
    filter_upwards [(eventually_gt_nhds hx.2).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hxy hy
    have hy' : y ∈ Set.Ico 0 r := ⟨hx.1.trans hxy.le,hy⟩
    exact (mul_le_mul_of_nonneg_left (hm hx hy' hxy.le) hy'.1).trans (fb y)
  simpa [F,G,← mul_assoc,← mul_div_assoc] using mul_le_mul_of_nonneg_left b hx.1

private lemma density_control {r t U : ℝ} (hr : 0 < r) (ht : t < r)
    (h : (r-t)*(5*r-3*t)*U^2 ≤ 4) :
    U ≤ 2 / (r * Real.sqrt (2*(1-t/r))) := by
  have hp := sub_pos.mpr ((div_lt_one hr).mpr ht)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = (r-t)*(2*r)*U^2 := by field_simp
    _ ≤ (r-t)*(5*r-3*t)*U^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht.le)) (sq_nonneg _)
    _ ≤ _ := by linarith

/-- The square root term bounds the growth of each finite pressure sum up to the edge. -/
private lemma partial_increment {r x : ℝ} {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ t ∈ Set.Ico 0 r, Summable (fun n => u n * t^n))
    (hb : ∀ t ∈ Set.Ico 0 r, (r-t)*(5*r-3*t)*(stepSeries u t)^2 ≤ 4)
    (N : ℕ) (hx : x ∈ Set.Ico 0 r) :
    partialPressure u N r - partialPressure u N x ≤ 2*Real.sqrt (2*(1-x/r)) := by
  have hr := hx.1.trans_lt hx.2
  have h : AntitoneOn (fun y => partialPressure u N y + 2*Real.sqrt (2*(1-y/r)))
      (Set.Ico 0 r) := by
    refine decreasing _ ?_
    intro t ht
    have hp : 0 < 2*(1-t/r) := mul_pos (by norm_num)
      (sub_pos.mpr ((div_lt_one hr).mpr ht.2))
    have hd := ((((hasDerivAt_id' t).div_const r).const_sub 1).const_mul 2).sqrt hp.ne'
    refine ⟨_, ?_, (partial_deriv u N t).add (hd.const_mul 2)⟩
    have b : (∑ n ∈ range N, u n * t^n) ≤ stepSeries u t :=
      (hs t ht).sum_le_tsum _ fun n _ => mul_nonneg (hu n) (pow_nonneg ht.1 n)
    have a := b.trans (density_control hr ht.2 (hb t ht))
    have hsq := Real.sqrt_pos.mpr hp
    field_simp at a ⊢
    linarith
  rw [sub_le_iff_le_add']
  refine le_of_tendsto (x := 𝓝[<] r)
    ((partial_deriv u N r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [(eventually_gt_nhds hx.2).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hxy hy
  have hy' : y ∈ Set.Ico 0 r := ⟨hx.1.trans hxy.le,hy⟩
  apply le_trans _ (h hx hy' hxy.le)
  exact le_add_of_nonneg_right (by positivity)

private lemma pressure_increment {r x : ℝ} {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ t ∈ Set.Ico 0 r, Summable (fun n => u n * t^n))
    (hb : ∀ t ∈ Set.Ico 0 r, (r-t)*(5*r-3*t)*(stepSeries u t)^2 ≤ 4)
    (hr : Summable (fun n => u n * r^(n+1) / (n+1:ℝ))) (hx : x ∈ Set.Ico 0 r) :
    edgePressure u r - edgePressure u x ≤ 2*Real.sqrt (2*(1-x/r)) := by
  have h₁ := hr.hasSum.tendsto_sum_nat
  have h₂ := (pressure_inside hu hx.1 hx.2.le hr).hasSum.tendsto_sum_nat
  exact le_of_tendsto (h₁.sub h₂)
    (Eventually.of_forall (fun n => partial_increment hu hs hb n hx))

/-- Reducing the argument by a factor 1−1/N halves each term of degree at least N. -/
private lemma geometric_cut {N : ℕ} (hN : 1 ≤ N) :
    let q := 1 - 1/(N:ℝ)
    0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, N ≤ n → 2*q^n ≤ 1 := by
  intro q
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hp).mpr hn)
  have h1 : q < 1 := sub_lt_self _ (by positivity)
  refine ⟨h0,h1,?_⟩
  intro n h
  have large : 2 ≤ (1+1/(N:ℝ))^N := by
    have w := one_add_mul_le_pow (a := 1/(N:ℝ)) (by linarith [show (0:ℝ) < 1/N by positivity]) N
    rw [mul_one_div,div_self hp.ne'] at w
    norm_num at w ⊢
    exact w
  have small : (1+1/(N:ℝ))*q ≤ 1 := by
    unfold q
    nlinarith [sq_nonneg (1/(N:ℝ))]
  calc
    _ ≤ 2*q^N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le h) (by norm_num)
    _ ≤ (1+1/(N:ℝ))^N*q^N := mul_le_mul_of_nonneg_right large (pow_nonneg h0 _)
    _ = ((1+1/(N:ℝ))*q)^N := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) small

private lemma tail_by_difference {r q : ℝ} {u : ℕ → ℝ} {N : ℕ} (hu : ∀ n, 0 ≤ u n)
    (hr : 0 < r) (hs : Summable (fun n => u n * r^(n+1) / (n+1:ℝ)))
    (hq : 0 ≤ q) (hq₁ : q < 1) (hpow : ∀ n : ℕ, N ≤ n → 2*q^n ≤ 1) :
    edgePressure u r - (∑ n ∈ range N, u n * r^(n+1) / (n+1:ℝ)) ≤
      2 * (edgePressure u r - edgePressure u (r*q)) := by
  let a := fun n : ℕ => u n * r^(n+1) / (n+1:ℝ)
  let b := fun n : ℕ => u n * (r*q)^(n+1) / (n+1:ℝ)
  have ha : Summable a := hs
  have hb : Summable b :=
    pressure_inside hu (mul_nonneg hr.le hq) (mul_le_of_le_one_right hr.le hq₁.le) hs
  have eq (n : ℕ) : b n = a n * q^(n+1) := by
    unfold a b
    rw [mul_pow]
    ring
  have h0 (n : ℕ) : 0 ≤ a n := div_nonneg (mul_nonneg (hu n) (pow_pos hr _).le) (by positivity)
  have dom (n : ℕ) : b n ≤ a n := by
    rw [eq]
    exact mul_le_of_le_one_right (h0 n) (pow_le_one₀ hq hq₁.le)
  have d : (∑' n, a (n+N)) ≤ 2 * (∑' n, a (n+N) - ∑' n, b (n+N)) := by
    have h₁ := (summable_nat_add_iff N).mpr ha
    have h₂ := (summable_nat_add_iff N).mpr hb
    rw [← h₁.tsum_sub h₂, ← (h₁.sub h₂).tsum_mul_left]
    refine h₁.tsum_le_tsum ?_ ((h₁.sub h₂).mul_left _)
    intro n
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (hpow (n+N+1) (by omega)) (h0 (n+N))]
  change (∑' n, a n) - (∑ n ∈ range N, a n) ≤ 2 * ((∑' n, a n) - ∑' n, b n)
  rw [← ha.sum_add_tsum_nat_add N,← hb.sum_add_tsum_nat_add N]
  linarith only [d,sum_le_sum (s := range N) (fun n _ => dom n)]

end Negative

/-- The scaled radial profile is dominated by the hard-rod profile. -/
theorem radialProfile {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (x : ℝ) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let z := x * stepSeries (rooted f) x
    let w := z / (2+z)
    edgePressure (rooted f) x ≤ 2*w ∧ w * Real.exp (1-w) ≤ x * growth f := by
  intro z w
  have hg : 0 < growth f := Real.exp_pos _
  have hu := (growthBounds hd hf).2.2.1
  have hp (n : ℕ) := zero_le_one.trans (hu n).1
  constructor
  · have hs := Negative.pressure_inside hp hx hr.le (edgeSum hd hf).1
    refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    unfold w z
    rw [← mul_div_assoc]
    exact Negative.partial_bound hg hu (universalODE hd hf) N hx hr
  · have h := Negative.weighted_end (U := stepSeries (rooted f))
      (r := (growth f)⁻¹) (fun _ ht => (Negative.series_sum hg hu ht.1 ht.2).2)
      (fun t ht => (uniformEdge hd hf t ht.1 ht.2).2.1) (x := x) ⟨hx,hr⟩
    rw [inv_inv] at h
    exact h

/-- Absolute mass in the tail at the radius of convergence. -/
theorem pressureTail {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (N : ℕ) (hN : 1 ≤ N) :
    let r := (growth f)⁻¹
    edgePressure (rooted f) r -
      (∑ n ∈ Finset.range N, rooted f n * r^(n+1) / (n+1:ℝ)) ≤
      6 / Real.sqrt N := by
  intro r
  have hr : 0 < r := inv_pos.mpr (Real.exp_pos _)
  have hu := (growthBounds hd hf).2.2.1
  have hp (n : ℕ) := zero_le_one.trans (hu n).1
  have hs := (edgeSum hd hf).1
  let q := 1 - 1/(N:ℝ)
  obtain ⟨hq,hq₁,hpow⟩ := Negative.geometric_cut hN
  have hx : r*q ∈ Set.Ico 0 r := ⟨mul_nonneg hr.le hq,mul_lt_of_lt_one_right hr hq₁⟩
  have hc := Negative.pressure_increment hp
    (fun t ht => (uniformEdge hd hf t ht.1 ht.2).1)
    (fun t ht => (uniformEdge hd hf t ht.1 ht.2).2.2) hs hx
  refine (Negative.tail_by_difference hp hr hs hq hq₁ hpow).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_div_cancel_left₀ _ hr.ne',show 1-q = 1/(N:ℝ) by unfold q; ring,
    mul_one_div,Real.sqrt_div (by norm_num),← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end
end MayerRatios
