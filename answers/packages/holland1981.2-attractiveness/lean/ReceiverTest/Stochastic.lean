module

public import ReceiverTest.GaussianCDF

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma markov_event {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (A : Set E) (f : E → ℝ) (c : ℝ) (hc : 0 < c)
    (hi : Integrable f P) (hn : ∀ ω, 0 ≤ f ω) (ha : ∀ ω ∈ A, c ≤ f ω) :
    P.real A ≤ (∫ ω, f ω ∂P)/c := by
  rw [le_div_iff₀ hc,mul_comm]
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hi c
  have hs : A ⊆ {ω | c ≤ f ω} := fun ω hω => ha ω hω
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hs) hc.le).trans h

lemma markov_square {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (f : E → ℝ) (c : ℝ) (hc : 0 < c)
    (hi : Integrable (fun ω => (f ω)^2) P) :
    P.real {ω | c < |f ω|} ≤ (∫ ω, (f ω)^2 ∂P)/c^2 := by
  refine markov_event P _ _ _ (by positivity) hi (fun _ => sq_nonneg _) ?_
  intro ω h
  rw [← sq_abs (f ω)]
  exact pow_le_pow_left₀ hc.le (le_of_lt h) 2

variable {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X Y Z : (i : ℕ) → Ω i → ℝ} {s : ℕ → ℝ}

def negligible (P : (i : ℕ) → Measure (Ω i)) (s : ℕ → ℝ)
    (X : (i : ℕ) → Ω i → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (P i).real {ω | δ*s i < |X i ω|} < ε

lemma negligible.combine (hx : negligible P s X) (hy : negligible P s Y)
    (h : ∀ i ω, |Z i ω| ≤ |X i ω| + |Y i ω|) : negligible P s Z := by
  intro δ hδ ε hε
  filter_upwards [hx (δ/2) (by positivity) (ε/2) (by positivity),
    hy (δ/2) (by positivity) (ε/2) (by positivity)] with i hi hj
  have he : {ω | δ*s i < |Z i ω|} ⊆
      {ω | δ/2*s i < |X i ω|} ∪ {ω | δ/2*s i < |Y i ω|} := by
    intro ω hw
    change δ*s i < |Z i ω| at hw
    change δ/2*s i < |X i ω| ∨ δ/2*s i < |Y i ω|
    by_contra! hn
    linarith only [hw,hn.1,hn.2,h i ω]
  apply (measureReal_mono he (μ := P i)).trans_lt
  apply (measureReal_union_le _ _).trans_lt
  linarith only [hi,hj]

omit [∀ i, IsProbabilityMeasure (P i)] in
lemma negligible_tendsto (h : negligible P s X) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i => (P i).real {ω | δ*s i < |X i ω|}) atTop (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ h' => Eventually.of_forall fun _ => h'.trans_le measureReal_nonneg,
    h δ hδ⟩

lemma stochastic_transfer (P : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X Y : (i : ℕ) → Ω i → ℝ) (m s : ℕ → ℝ) (v : ℝ) (hv : 0 < v)
    (hs : ∀ i, 0 ≤ s i)
    (h : negligible P s (fun i ω => Y i ω-X i ω))
    (hx : Tendsto (fun i => kolmogorov (fun t => (P i).real {ω | X i ω ≤ m i+s i*t})
      (fun x => normalCDF (x/Real.sqrt v))) atTop (𝓝 0)) :
    Tendsto (fun i => kolmogorov (fun t => (P i).real {ω | Y i ω ≤ m i+s i*t})
      (fun x => normalCDF (x/Real.sqrt v))) atTop (𝓝 0) := by
  refine kol_normal_of_pointwise hv (fun _ => unit_probability _ _) ?_ ?_
  · intro i u w huw
    refine measureReal_mono ?_
    intro ω hω
    exact le_trans hω (add_le_add_right (mul_le_mul_of_nonneg_left huw (hs i)) _)
  intro t
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G := fun z => normalCDF (z/Real.sqrt v)
  have hc : Continuous G := normal_cont.comp (continuous_id.div_const _)
  obtain ⟨δ,hδ,h₁,h₂⟩ := local_sandwich hc t (ε/4) (by positivity)
  have hX := (tendsto_kol_iff (fun _ => unit_probability _ _) (fun _ => normal_unit _)).mp hx
  filter_upwards [h δ hδ (ε/4) (by positivity),hX (ε/4) (by positivity)] with i herr hF
  let E := {ω | δ*s i < |Y i ω-X i ω|}
  let A (t : ℝ) := {ω | X i ω ≤ m i + s i*t}
  let B := {ω | Y i ω ≤ m i+s i*t}
  have hu : B ⊆ A (t+δ) ∪ E := by
    intro ω hB
    by_cases hw : ω ∈ E
    · exact Or.inr hw
    left
    change Y i ω ≤ m i + s i*t at hB
    have he := (abs_le.mp (not_lt.mp (show ¬δ*s i < |Y i ω-X i ω| from hw))).1
    change X i ω ≤ m i + s i*(t+δ)
    linarith
  have hl : A (t-δ) ⊆ B ∪ E := by
    intro ω hA
    by_cases hw : ω ∈ E
    · exact Or.inr hw
    left
    change X i ω ≤ m i + s i*(t-δ) at hA
    have he := (abs_le.mp (not_lt.mp (show ¬δ*s i < |Y i ω-X i ω| from hw))).2
    change Y i ω ≤ m i + s i*t
    linarith
  have up := (measureReal_mono hu (μ := P i)).trans (measureReal_union_le _ _)
  have lo := (measureReal_mono hl (μ := P i)).trans (measureReal_union_le _ _)
  rw [Real.dist_eq,abs_lt]
  change (P i).real E < ε/4 at herr
  change ∀ z, |(P i).real (A z) - G z| < ε/4 at hF
  change -ε < (P i).real B - G t ∧ (P i).real B - G t < ε
  constructor <;> linarith only [up,lo,herr,hε,(abs_lt.mp h₁).1,(abs_lt.mp h₂).2,
    (abs_lt.mp (hF (t-δ))).1,(abs_lt.mp (hF (t+δ))).2]

end ReceiverTest
