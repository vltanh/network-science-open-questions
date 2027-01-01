module

public import ReceiverTest.Stochastic

@[expose] public section

namespace ReceiverTest.Rare

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]

/-- Events whose probabilities tend to one on the sequence of sample spaces. -/
def whp : Filter (Sigma Ω) where
  sets := {s | Tendsto (fun i => (P i).real {ω | (⟨i,ω⟩ : Sigma Ω) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => measureReal_nonneg) ?_
    intro i
    exact measureReal_mono fun _ h => fun hs' => h (hst hs')
  inter_sets := by
    intro s t hs ht
    change Tendsto _ atTop (𝓝 (0:ℝ)) at hs ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto _ atTop (𝓝 (0:ℝ)) from (zero_add (0:ℝ)) ▸ hs.add ht)
      (fun _ => measureReal_nonneg) ?_
    intro i
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω h
    exact not_and_or.mp h

lemma high {p : Sigma Ω → Prop} :
    (∀ᶠ w in whp P, p w) ↔
      Tendsto (fun i => (P i).real {ω | ¬p ⟨i,ω⟩}) atTop (𝓝 0) := Iff.rfl

lemma indices : Tendsto Sigma.fst (whp P) atTop := by
  refine tendsto_def.mpr fun s hs => ?_
  show ∀ᶠ w in whp P, w.1 ∈ s
  apply (high P).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs] with i hi
  simp [hi]

lemma eventually_bound (A : (i : ℕ) → Set (Ω i)) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, (P i).real (A i) ≤ b i) :
    ∀ᶠ w in whp P, w.2 ∉ A w.1 := by
  rw [high]
  simp only [not_not]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => measureReal_nonneg) h

lemma negligible_of_limit {X : (i : ℕ) → Ω i → ℝ}
    (hx : Tendsto (fun w : Sigma Ω => X w.1 w.2) (whp P) (𝓝 0)) :
    negligible P (fun _ => 1) X := by
  intro δ hδ ε hε
  have h := (Metric.tendsto_nhds.mp hx δ hδ).mono fun w hw => le_of_lt hw
  simp only [Real.dist_eq,sub_zero] at h
  rw [high] at h
  simp only [not_le] at h
  simpa only [mul_one] using h.eventually (gt_mem_nhds hε)

lemma limit_of_negligible {X : (i : ℕ) → Ω i → ℝ} (hx : negligible P (fun _ => 1) X) :
    Tendsto (fun w : Sigma Ω => X w.1 w.2) (whp P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hh := negligible_tendsto hx (δ/2) (by positivity)
  have h : ∀ᶠ w in whp P, |X w.1 w.2| ≤ δ/2 := by
    rw [high]
    simpa only [not_le,mul_one] using hh
  filter_upwards [h] with w hw
  rw [Real.dist_eq,sub_zero]
  exact hw.trans_lt (by linarith)

variable {Ω' : ℕ → Type} [∀ i, MeasurableSpace (Ω' i)]
    [∀ i, Countable (Ω' i)] [∀ i, MeasurableSingletonClass (Ω' i)]
    (Q : (i : ℕ) → Measure (Ω' i)) [∀ i, IsProbabilityMeasure (Q i)]

lemma high_map (F : (i : ℕ) → Ω i → Ω' i)
    (hm : ∀ i, Measurable (F i)) (he : ∀ i, (P i).map (F i) = Q i)
    (p : (i : ℕ) → Ω' i → Prop) :
    (∀ᶠ w in whp Q, p w.1 w.2) ↔ (∀ᶠ w in whp P, p w.1 (F w.1 w.2)) := by
  rw [high,high]
  have hh (i : ℕ) : (Q i).real {ω | ¬p i ω} = (P i).real {ω | ¬p i (F i ω)} := by
    rw [← he i,Measure.real,Measure.real,Measure.map_apply (hm i) MeasurableSet.of_discrete]
    rfl
  simp only [hh]

lemma push (F : (i : ℕ) → Ω i → Ω' i)
    (hm : ∀ i, Measurable (F i)) (he : ∀ i, (P i).map (F i) = Q i) :
    Tendsto (fun w : Sigma Ω => (⟨w.1,F w.1 w.2⟩ : Sigma Ω')) (whp P) (whp Q) := by
  refine tendsto_def.mpr fun s hs => ?_
  exact (high_map P Q F hm he (fun i ω => (⟨i,ω⟩ : Sigma Ω') ∈ s)).mp hs

lemma small_nonneg (X : (i : ℕ) → Ω i → ℝ)
    (h : ∀ᶠ i in atTop, Integrable (X i) (P i) ∧ ∀ ω, 0 ≤ X i ω)
    (hl : Tendsto (fun i => ∫ ω, X i ω ∂P i) atTop (𝓝 0)) :
    Tendsto (fun w : Sigma Ω => X w.1 w.2) (whp P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  rw [high]
  simp only [Real.dist_eq,sub_zero,not_lt]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ atTop (𝓝 (0:ℝ)) from (zero_div δ) ▸ hl.div_const δ)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h] with i hi
  apply markov_event _ _ _ _ hδ hi.1 hi.2
  intro ω hω
  exact (show δ ≤ |X i ω| from hω).trans (abs_of_nonneg (hi.2 ω)).le

end

end ReceiverTest.Rare
