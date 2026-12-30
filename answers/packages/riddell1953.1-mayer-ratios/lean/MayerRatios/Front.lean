module

public import MayerRatios.FrontFull
public import MayerRatios.FrontNeed

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Front

/-- Approaching the negative edge is equivalent to having arbitrarily full patches. -/
theorem edgeApproach {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ z ∈ Metric.ball (-(radius f : ℂ)) ε, gasSum f (A n) z = 0) ↔
      ∀ L h : ℝ, 0 < L → 0 < h → ∀ᶠ n in atTop, (centres (A n) L h).Nonempty := by
  constructor
  · intro hz L h hL hh
    obtain ⟨ε,C,he,_,hu⟩ := necessary hd hf hL hh
    filter_upwards [hz ε he] with n hn
    have hg := Zeros.entire_region hf (ha n) (Shore.Translation.finite (hv n))
    have hpos := hu _ (ha n) (hv n) 1 (oneZero hg.1 hn)
    by_contra he'
    rw [Set.not_nonempty_iff_eq_empty.mp he',measureReal_empty,mul_zero] at hpos
    exact one_pos.not_ge hpos
  · intro hp ε he
    obtain ⟨L,h,hL,hh,hz⟩ := nearCube hd hf he
    filter_upwards [hp L h hL hh] with n hn
    exact hz _ (ha n) (hv n) hn

/-- Positive zero density requires a positive volume fraction at each fixed scale. -/
theorem edgeMultiplicity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      zerosAtLeast (gasSum f (A n)) (Metric.ball (-(radius f : ℂ)) ε) (c*volume.real (A n))) ↔
      ∀ L h : ℝ, 0 < L → 0 < h → ∃ b : ℝ, 0 < b ∧
        ∀ᶠ n in atTop, b * volume.real (A n) ≤ volume.real (centres (A n) L h) := by
  constructor
  · intro hz L h hL hh
    obtain ⟨ε,C,he,hC,hu⟩ := necessary hd hf hL hh
    obtain ⟨c,hc,hz'⟩ := hz ε he
    refine ⟨c/C,div_pos hc hC,?_⟩
    filter_upwards [hz'] with n hn
    rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm _ C]
    exact hu _ (ha n) (hv n) _ hn
  · intro hp ε he
    obtain ⟨t,K,ht,hK,hu⟩ := sectionTest hd hf he
    obtain ⟨L,h,hL,hh,hp'⟩ := largePatch hd hf ht
    obtain ⟨b,hb,hb'⟩ := hp L h hL hh
    let V := volume.real (Metric.closedBall (0 : Space d) L)
    have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hL).ne'
      measure_closedBall_lt_top.ne
    obtain ⟨N,hN⟩ := hp' (V*K/b)
    obtain ⟨c,hc,hz⟩ := hu N
    refine ⟨c,hc,?_⟩
    filter_upwards [hb'] with n hn
    apply hz _ (ha n) (hv n)
    refine le_of_mul_le_mul_left ?_ hV
    calc
      _ = V*K/b * (b * volume.real (A n)) := by field_simp
      _ ≤ V*K/b * volume.real (centres (A n) L h) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ _ := patchTotal hf (ha n) (hv n) hL ((Spread.positive hf).trans ht) N (hN _ (ha n))

end
end MayerRatios
