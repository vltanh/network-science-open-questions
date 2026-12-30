module

public import FiberBound.RenewalJoin

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

namespace Renewal

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- Transfer a linear test from all scores to their supremum. -/
lemma weighted_lub {K : Set ℝ} {b t u : ℝ} (hb : IsLUB K b)
    (ht : 0 ≤ t) (hu : ∀ z ∈ K, t*z ≤ u) : t*b ≤ u := by
  rcases ht.eq_or_lt with ht|ht
  · obtain ⟨z,hz⟩ := hb.nonempty
    simpa [← ht] using hu z hz
  · rw [mul_comm,← le_div_iff₀ ht]
    exact hb.2 fun z hz => (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hu z hz)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → V → V → Prop} {A : Ω → V → Finset V} [Countable V]

/-- Integrate the pointwise degree loss over an independent test partition.
The dependence between the marks and the finite pieces is unrestricted. -/
lemma Coupling.compare (h : Coupling R e μ B A) (he : cayley R e S) {b : ℝ}
    (hb : b ∈ upperBounds (bondScores R e S)) (s : ℝ) (hs : s ∈ lawScores R e) :
    (∫ ω, augmented R e S (B ω) (A ω) ∂μ) ≤
      b + μ.real {ω | marked (B ω) (e 1)} * (S.card - s) := by
  obtain ⟨Y,m,ν,T,hν,ht,hr,hts,rfl⟩ := hs
  have htr : readable T := hr
  let E := {ω | marked (B ω) (e 1)}
  let J (z : Ω × Y) := join R (B z.1) (A z.1) (T z.2)
  let f (ω : Ω) := augmented R e S (B ω) (A ω)
  let g (y : Y) := (S.card : ℝ) - induced R (T y (e 1)) (e 1)
  have he' : MeasurableSet E := measurableSet_setOfPred.mpr (h.toLaw.mark_measurable _)
  have hi : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator he'
  have hint := htr.int (μ := ν) (e 1) (fun K => induced R K (e 1)) _ (fun _ => he.bound _ _)
  have hg : Integrable g ν := (integrable_const _).sub hint
  have hj : (∫ z, degree e S (J z) ∂μ.prod ν) ≤ b := by
    refine hb ⟨Ω × Y,inferInstance,μ.prod ν,J,inferInstance,fun z => h.finite he z.1 (ht z.2),
      h.join_measurable htr,?_,rfl⟩
    intro k
    obtain ⟨σ,hσ,hm⟩ := hts k
    exact h.join_invariant he k σ hσ hm
  have hi' : Integrable (fun z => degree e S (J z)) (μ.prod ν) :=
    degree_int (h.join_measurable htr) e S
  have hm : (∫ z, f z.1 ∂μ.prod ν) ≤
      ∫ z, degree e S (J z) + E.indicator 1 z.1 * g z.2 ∂μ.prod ν := by
    refine integral_mono ((h.augmented_int he).comp_fst ν) (hi'.add (hi.mul_prod hg)) ?_
    exact fun z => h.charge he z.1 (T z.2)
  rw [integral_fun_fst,probReal_univ,one_smul,integral_add hi' (hi.mul_prod hg),
    integral_prod_mul,integral_indicator_one he'] at hm
  have hmean : (∫ y, g y ∂ν) = S.card - ∫ y, induced R (T y (e 1)) (e 1) ∂ν := by
    rw [show g = fun y => (S.card : ℝ) - induced R (T y (e 1)) (e 1) from rfl,
      integral_sub (integrable_const _) hint,integral_const,probReal_univ,one_smul]
  rw [hmean] at hm
  exact hm.trans (add_le_add_left hj _)

/-- Taking independent test scores up to their supremum bounds the augmented degree. -/
lemma Coupling.upper (h : Coupling R e μ B A) (he : cayley R e S) {b θ : ℝ}
    (hb : IsLUB (bondScores R e S) b) (hθ : 0 ≤ θ)
    (hp : θ = μ.real {ω | marked (B ω) (e 1)}) :
    (∫ ω, augmented R e S (B ω) (A ω) ∂μ) ≤ (1-θ)*b + θ*S.card := by
  let z := ∫ ω, augmented R e S (B ω) (A ω) ∂μ
  have ht : θ*b ≤ b + θ*S.card - z := by
    refine weighted_lub hb hθ fun c hc => ?_
    obtain ⟨s,hs,hcs⟩ := (completion _ _ _ he).2 c hc
    have hu : z ≤ b + θ*(S.card - s) := hp ▸ h.compare he hb.1 s hs
    linarith [mul_le_mul_of_nonneg_left hcs hθ]
  change z ≤ _
  linarith

/-- The bound is strict when the root has positive probability of lying in a finite component. -/
lemma strict [Infinite V] (he : cayley R e S) {b θ z : ℝ}
    (hb : IsLUB (bondScores R e S) b) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hz : z ∈ rootScores R e S θ) : z < (1-θ)*b + θ*S.card := by
  obtain ⟨Y,m,ν,D,hν,hd,hm,hs,hp,rfl⟩ := hz
  have h : Law R e ν D := ⟨hd,hm,hs⟩
  obtain ⟨Z,m',μ',D',A',hμ',hc,heq,hg⟩ := h.gain he (hp ▸ hθ')
  exact hg.trans_le (hc.upper he hb hθ (hp.trans heq))

end Renewal
end FiberBound
