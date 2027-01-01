module

public import CliqueSubdivisions.ExpClockEscape

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

attribute [local instance] unitProbability

lemma null_sections (d : ℕ) {S : Set Ω} (hS : MeasurableSet S)
    (h : ∀ ω : Ω, {x : ℝ | push d x ω ∈ S}.Subsingleton) : law S = 0 := by
  have hc : expMeasure 1 ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  rw [←(push_preserving d).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hS.preimage (push_measurable d))]
  have hz (ω : Ω) : expMeasure 1 {x | push d x ω ∈ S} = 0 :=
    hc ((h ω).measure_zero volume)
  exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall hz)

lemma gamma_avoid (d b : ℕ) (x : ℝ) : ∀ᵐ ω ∂law, Γ d (b+1) ω ≠ x := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply null_sections d (measurableSet_eq_fun (gamma_measurable d (b+1)) measurable_const)
  intro ω u hu v hv
  change Γ d (b+1) (push d u ω) = x at hu
  change Γ d (b+1) (push d v ω) = x at hv
  rw [gamma_push] at hu hv
  exact add_left_cancel (hu.trans hv.symm)

lemma endpoint_ae (T : ℝ) : ∀ᵐ ω ∂law, ∀ d : ℕ, ¬ JumpAt d T ω := by
  refine ae_all_iff.mpr fun d => ?_
  simp only [JumpAt,not_exists]
  exact ae_all_iff.mpr fun b => gamma_avoid d b _

def powerCoincidence (d e i j : ℕ) : Set Ω :=
  {ω | 0 < Γ d (i+1) ω ∧
    (Γ d (i+1) ω * d.factorial)^e = (Γ e (j+1) ω * e.factorial)^d}

lemma distinct_power {d e : ℕ} (hne : d ≠ e) (he : e ≠ 0) (i j : ℕ) :
    ∀ᵐ ω ∂law, ω ∉ powerCoincidence d e i j := by
  rw [ae_iff]
  simp only [not_not]
  have hm : MeasurableSet (powerCoincidence d e i j) :=
    (measurableSet_lt measurable_const (gamma_measurable _ _)).inter
      (measurableSet_eq_fun (((gamma_measurable _ _).mul_const _).pow_const _)
        (((gamma_measurable _ _).mul_const _).pow_const _))
  apply null_sections d hm
  intro ω x hx y hy
  simp only [powerCoincidence,Set.mem_ofPred_eq,gamma_push,gamma_push_other hne.symm] at hx hy
  have hf : 0 < (d.factorial : ℝ) := by positivity
  have h := (pow_left_inj₀ (mul_pos hx.1 hf).le (mul_pos hy.1 hf).le he).mp
    (hx.2.trans hy.2.symm)
  exact add_left_cancel (mul_right_cancel₀ hf.ne' h)

lemma no_tie_ae {d e : ℕ} (hne : d ≠ e) (he : e ≠ 0) :
    ∀ᵐ ω ∂law, ∀ t : ℝ, JumpAt d t ω → ¬ JumpAt e t ω := by
  have hh : ∀ᵐ ω ∂law, ∀ i j, ω ∉ powerCoincidence d e i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => distinct_power hne he i j
  filter_upwards [hh,strict_ae] with ω hω hs
  rintro t ⟨i,hi⟩ ⟨j,hj⟩
  apply hω i j
  refine ⟨(gamma_zero d ω).symm.trans_lt (hs d (Nat.zero_lt_succ _)),?_⟩
  rw [hi,hj,intensity,intensity,div_mul_cancel₀ _ (by positivity),
    div_mul_cancel₀ _ (by positivity),← pow_mul,← pow_mul,Nat.mul_comm d e]

lemma separate_ae : ∀ᵐ ω ∂law, ∀ d e : ℕ, 4 ≤ d → 4 ≤ e → d ≠ e →
    ∀ t : ℝ, JumpAt d t ω → ¬ JumpAt e t ω := by
  refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun e => ?_
  by_cases h : 4 ≤ d ∧ 4 ≤ e ∧ d ≠ e
  · filter_upwards [no_tie_ae h.2.2 (by omega)] with ω hh
    exact fun _ _ _ => hh
  exact Eventually.of_forall fun _ hd he hne => False.elim (h ⟨hd,he,hne⟩)

end CliqueSubdivisions.Arrival.Exponential
