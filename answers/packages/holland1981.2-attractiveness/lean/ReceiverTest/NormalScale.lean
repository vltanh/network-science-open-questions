module

public import ReceiverTest.Stochastic

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Fitting

variable {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)] {P : (i : ℕ) → Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {s a : ℕ → ℝ} {X Y Z : (i : ℕ) → Ω i → ℝ}

def gauss (P : (i : ℕ) → Measure (Ω i)) (s : ℕ → ℝ) (X : (i : ℕ) → Ω i → ℝ) :=
  Tendsto (fun i => kolmogorov (fun t => (P i).real {ω | X i ω ≤ s i*t}) normalCDF)
    atTop (𝓝 0)

lemma gauss.point (h : gauss P s X) (t : ℝ) :
    Tendsto (fun i => (P i).real {ω | X i ω ≤ s i*t}) atTop (𝓝 (normalCDF t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_kol_iff (fun _ => unit_probability _ _) normal_unit).mp h ε hε]
    with i hi
  rw [Real.dist_eq]
  exact hi t

lemma gauss.transfer (h : gauss P s X) (hs : ∀ i, 0 ≤ s i)
    (he : negligible P s (fun i ω => Y i ω - X i ω)) : gauss P s Y := by
  have hh := stochastic_transfer P X Y (fun _ => 0) s 1 one_pos hs he
  simp only [zero_add,Real.sqrt_one,div_one] at hh
  exact hh h

lemma scale_error {B : ℝ} (hp : 0 < B) (hx : negligible P s X)
    (h : ∀ᶠ i in atTop, s i ≤ B*a i) : negligible P a X := by
  intro δ hδ ε hε
  filter_upwards [h,hx (δ/B) (by positivity) ε hε] with i hi he
  apply lt_of_le_of_lt _ he
  refine measureReal_mono ?_
  intro ω hω
  have ht : δ/B * s i ≤ δ * a i := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hi hδ.le]
  exact ht.trans_lt hω

lemma mult_error (hx : negligible P s X) (b : ℝ) :
    negligible P s (fun i ω => X i ω*b) := by
  intro δ hδ ε hε
  have hp : 0 < 1+|b| := by positivity
  filter_upwards [hx (δ/(1+|b|)) (by positivity) ε hε] with i hi
  apply lt_of_le_of_lt _ hi
  refine measureReal_mono ?_
  intro ω hω
  change δ/(1+|b|)*s i < |X i ω|
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  change δ*s i < |X i ω*b| at hω
  rw [abs_mul] at hω
  linarith [abs_nonneg (X i ω)]

lemma negligible_zero (P : (i : ℕ) → Measure (Ω i)) (hs : ∀ᶠ i in atTop, 0 < s i) :
    negligible P s (fun _ _ => 0) := by
  intro δ hδ ε hε
  filter_upwards [hs] with i hi
  have hh : 0 < δ*s i := by positivity
  simpa [hh.not_gt] using hε

lemma abs_error (hx : negligible P s X) (he : ∀ i ω, |Y i ω| ≤ |X i ω|) :
    negligible P s Y := by
  intro δ hδ ε hε
  filter_upwards [hx δ hδ ε hε] with i hi
  apply lt_of_le_of_lt _ hi
  exact measureReal_mono fun ω ho => lt_of_lt_of_le ho (he i ω)

lemma compare_event (P : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (A B E : (i : ℕ) → Set (Ω i))
    (he : Tendsto (fun i => (P i).real (E i)) atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ ω, ω ∉ E i → (ω ∈ A i ↔ ω ∈ B i))
    {v : ℝ} (hb : Tendsto (fun i => (P i).real (B i)) atTop (𝓝 v)) :
    Tendsto (fun i => (P i).real (A i)) atTop (𝓝 v) := by
  have hl := hb.sub he
  have hu := hb.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h] with i hi
    rw [sub_le_iff_le_add]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hw
    exact or_iff_not_imp_right.mpr fun hω => (hi ω hω).mpr hw
  · filter_upwards [h] with i hi
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hw
    exact or_iff_not_imp_right.mpr fun hω => (hi ω hω).mp hw

lemma gauss.divide (h : gauss P s X) (hs : ∀ i, 0 ≤ s i) (hp : ∀ᶠ i in atTop, 0 < s i)
    (he : negligible P s (fun i ω => Y i ω - s i))
    (hz : ∀ i ω, 0 < Y i ω → Z i ω = X i ω / Y i ω) :
    Tendsto (fun i => kolmogorov (fun t => (P i).real {ω | Z i ω ≤ t}) normalCDF)
      atTop (𝓝 0) := by
  refine kol_of_pointwise (fun _ => unit_probability _ _) normal_unit
    (fun _ _ _ hab => measureReal_mono fun _ hw => le_trans hw hab)
    normal_strict.monotone normal_cont normal_limits.1 normal_limits.2 ?_
  intro t
  let W := fun i ω => X i ω - (Y i ω - s i)*t
  have hw : gauss P s W := h.transfer hs (abs_error (mult_error he t)
    (fun i ω => by simp [W]))
  refine compare_event P _ _ _ (negligible_tendsto he (1/2) (by norm_num)) ?_ (hw.point t)
  filter_upwards [hp] with i hi
  intro ω hω
  have hh := (abs_le.mp (not_lt.mp (show ¬ 1/2*s i < |Y i ω-s i| from hω))).1
  have hu : 0 < Y i ω := by linarith
  change Z i ω ≤ t ↔ W i ω ≤ s i*t
  rw [hz i ω hu, div_le_iff₀ hu]
  unfold W
  constructor <;> intro ht <;> linarith only [ht]

lemma gauss.change_scale (h : gauss P s X) (hs : ∀ i, 0 ≤ s i)
    (hp : ∀ᶠ i in atTop, 0 < s i)
    (hv : Tendsto (fun i => a i / s i) atTop (𝓝 1)) :
    Tendsto (fun i => kolmogorov (fun t => (P i).real {ω | X i ω / a i ≤ t}) normalCDF)
      atTop (𝓝 0) := by
  refine h.divide hs hp (Y := fun i _ => a i) ?_ (fun _ _ _ => rfl)
  intro δ hδ ε hε
  filter_upwards [hp,(Metric.tendsto_nhds.mp hv) δ hδ] with i hi hh
  rw [Real.dist_eq, div_sub_one hi.ne', abs_div, abs_of_pos hi,div_lt_iff₀ hi] at hh
  simpa [hh.not_gt] using hε

lemma gauss.from_scaled {m : ℕ → ℝ} {v : ℝ} (hv : 0 < v)
    (h : Tendsto (fun i => kolmogorov
      (fun t => (P i).real {ω | X i ω ≤ m i + s i*t}) (fun t => normalCDF (t/Real.sqrt v)))
      atTop (𝓝 0)) :
    gauss P (fun i => s i*Real.sqrt v) (fun i ω => X i ω - m i) := by
  have ht := (tendsto_kol_iff (fun _ => unit_probability _ _)
    (fun _ => normal_unit _)).mp h
  refine (tendsto_kol_iff (fun _ => unit_probability _ _) normal_unit).mpr ?_
  intro ε hε
  filter_upwards [ht ε hε] with i hi t
  have h₁ := hi (Real.sqrt v*t)
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hv).ne'] at h₁
  simpa only [sub_le_iff_le_add',mul_assoc] using h₁

omit [∀ i, IsProbabilityMeasure (P i)] in
lemma deterministic_vanish {u : ℕ → ℝ} (hu : Tendsto (fun i => u i / s i) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, 0 < s i) : negligible P s (fun i _ => u i) := by
  intro δ hδ ε hε
  filter_upwards [hs,Metric.tendsto_nhds.mp hu δ hδ] with i hi hh
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hi,div_lt_iff₀ hi] at hh
  simpa [hh.not_gt] using hε

end Fitting
end ReceiverTest
