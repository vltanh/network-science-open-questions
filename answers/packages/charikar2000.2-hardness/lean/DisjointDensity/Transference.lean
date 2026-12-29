module

public import DisjointDensity.Inherit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type} [Fintype V]

theorem calibrated_radius {H R : Kernel V} (hH : Stochastic H)
    (hR : Stochastic R) {μ : ℝ} (hμ : 0 ≤ μ)
    (f : V → ℝ) (hz : ∑ i, f i = 0) :
    |form (calibrated H R μ) f f| ≤ (1 + μ) * (length₂ f) ^ 2 := by
  have hzero : form (uniform V) f f = 0 := by
    rw [form_action]
    apply sum_eq_zero
    intro i _
    simp [action, uniform, ← mul_sum, hz]
  have h := regular_cauchy H 1 hH.1 hH.2.1 hH.2.2 (by norm_num) f f
  have h' := regular_cauchy R 1 hR.1 hR.2.1 hR.2.2 (by norm_num) f f
  change |form (fun i j => H i j + uniform V i j + μ * R i j) f f| ≤ _
  rw [form_sum, hzero, add_zero]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hμ]
  exact (add_le_add h (mul_le_mul_of_nonneg_left h' hμ)).trans_eq (by ring)

theorem realization_near {H R : Kernel V} {γ μ W ε : ℝ}
    (hc : Realizes H R γ) (hμ : Calibration μ) (hw : 0 ≤ W) {G : Arc V}
    (h : Near (adjacency G) (times W (calibrated H R μ)) ε) :
    Sandwich G (W * (γ + 1 / 2 + μ) - ε) (W * (γ + 1 / 2 + μ) + ε) ∧
    SpectralBound G (W * (1 + μ) + ε) := by
  have hr (S T : Finset V) :
      |(edges G S T : ℝ) - W * rectangle (calibrated H R μ) S T| ≤ ε * scale S T := by
    have h' := robust V _ _ ε h S T
    rw [rect_adj, ← form_mark, form_times, form_mark] at h'
    exact h'
  obtain ⟨hH, hd, hR, hcut, S, hs, hc, hS⟩ := hc
  refine ⟨⟨?_, S, hs, ?_⟩, ?_⟩
  · intro X Y hXY
    have hc' := transfer V H R γ μ hH hd hR hcut hμ X Y hXY
    linarith only [(abs_le.mp (hr X Y)).2, mul_le_mul_of_nonneg_left hc' hw]
  · have he := (abs_le.mp (hr S Sᶜ)).1
    rw [attainment V H R γ μ S hs hc hS] at he
    linarith only [he]
  · intro f hz
    have he := h f f
    rw [form_times] at he
    have hl := mul_le_mul_of_nonneg_left (calibrated_radius hH hR hμ.1 f hz) hw
    rw [← abs_of_nonneg hw] at hl
    rw [← abs_mul, abs_of_nonneg hw] at hl
    rw [abs_le] at he hl ⊢
    constructor <;> linarith only [he, hl]

/-- A sparse simple regular graph inherits the calibrated score and spectral bound.
See `thm:transferGap`. -/
theorem transferGap (V K : Type) [Fintype V] [Field K] [Fintype K]
    (A P B E R : Kernel V) (L : V → V → Finset K)
    (D : ℕ) (d δ γ μ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hc : Realizes (threeStep P B) R γ) (hμ : Calibration μ)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hm : Near A P δ) (he : Near E (uniform V) δ)
    (hl : regularLabels L D) (hw : multiple L = times d (sparse A B E R μ)) :
    let G := simpleLift L
    let W := massScale K d
    let ε := liftError K D d δ
    Simple G ∧ Regular G (D * Fintype.card K) ∧
    Sandwich G (W * (γ + 1 / 2 + μ) - ε) (W * (γ + 1 / 2 + μ) + ε) ∧
    SpectralBound G (W * (1 + μ) + ε) := by
  obtain ⟨hG,hreg⟩ := simplicity V K L D hl
  refine ⟨hG, hreg, ?_⟩
  have hm' : 0 ≤ massScale K d := mul_nonneg hd (Nat.cast_nonneg _)
  apply realization_near (inflate_profile (Fiber K) hc) hμ hm'
  have herr := fiberError V K L D hl
  have mix := replacement V A P B E R μ δ hA hP hB hδ hm he
  have hnear := near_times (inflation V (Fiber K) _ _ _ (by positivity) mix) hm'
  rw [scatter_inflate] at hnear
  have hmult : times (Fintype.card K) (inflate (Fiber K) (multiple L)) =
      times (massScale K d) (inflate (Fiber K) (sparse A B E R μ)) := by
    rw [hw]
    ext i j
    unfold times inflate massScale
    ring
  rw [hmult] at herr
  unfold liftError
  rw [add_comm]
  exact near_add herr hnear

end DisjointDensity
