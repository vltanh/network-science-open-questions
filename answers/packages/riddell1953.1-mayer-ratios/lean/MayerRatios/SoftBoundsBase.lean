module

public import MayerRatios.SoftDefs

@[expose] public section

namespace MayerRatios.Soft.Bounds

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {M q : ℝ}

/-- The integrand of the correction coefficient, including the initial term. -/
def term (f : Space 1 → ℝ) (s : ℂ) : ℕ → (ℝ → ℝ) → ℝ → ℂ
  | 0, p, y => Complex.exp (-s*y) * (1 - (p y : ℂ))
  | n+1, p, y => Complex.exp (-s*y) * p y *
      (corr f s n (place f p y) - corr f s n (gap f))

lemma value (f : Space 1 → ℝ) (s : ℂ) (n : ℕ) (p : ℝ → ℝ) :
    corr f s n p = ∫ y : ℝ in Set.Icc 0 6, term f s n p y := by
  cases n <;> simp only [corr,term]

private lemma joint (hf : Law f) (s : ℂ) (n : ℕ) :
    ∀ {X : Type} [MeasurableSpace X] {p : X → ℝ → ℝ},
      Measurable (Function.uncurry p) →
        Measurable (fun w : X × ℝ => term f s n (p w.1) w.2) := by
  induction n with
  | zero =>
    intro X _ p hp
    simp only [term]
    exact (measurable_const.mul measurable_snd.complex_ofReal).cexp.mul
      (measurable_const.sub hp.complex_ofReal)
  | succ n ih =>
    intro X _ p hp
    let next := fun w : X × ℝ => place f (p w.1) w.2
    have hm : Measurable (Function.uncurry next) := by
      have h₁ : Measurable (fun z : (X × ℝ) × ℝ => z.1.1) := measurable_fst.comp measurable_fst
      have h₂ : Measurable (fun z : (X × ℝ) × ℝ => z.1.2) := measurable_snd.comp measurable_fst
      exact ((gap_meas hf).comp measurable_snd).mul
        (hp.comp (h₁.prodMk (h₂.add (measurable_snd.max measurable_const))))
    have hi : Measurable (fun w => corr f s n (next w)) := by
      simp only [value f s n]
      exact ((ih hm).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Icc (0:ℝ) 6))).measurable
    simp only [term]
    exact ((measurable_const.mul measurable_snd.complex_ofReal).cexp.mul hp.complex_ofReal).mul
      (hi.sub measurable_const)

lemma term_meas (hf : Law f) (hp : State f p) (s : ℂ) (n : ℕ) :
    Measurable (term f s n p) := by
  have hm : Measurable (Function.uncurry fun _ : ℝ => p) := hp.meas.comp measurable_snd
  exact (joint hf s n hm).comp (measurable_const.prodMk measurable_id : Measurable fun y => ((0:ℝ),y))

lemma exp_bound (hs : ‖s‖ ≤ M) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) :
    ‖Complex.exp (-s*y)‖ ≤ Real.exp (6*M) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.neg_re,mul_comm,Real.exp_le_exp]
  have ht := ((neg_le_abs s.re).trans (Complex.abs_re_le_norm s)).trans hs
  exact (mul_le_mul_of_nonneg_left ht hy.1).trans
    (mul_le_mul_of_nonneg_right hy.2 ((norm_nonneg _).trans hs))

lemma first_norm (hf : Law f) (hp : State f p) (hs : ‖s‖ ≤ M)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) :
    ‖term f s 0 p y‖ ≤ Real.exp (6*M) := by
  rw [term,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (hp.le hf hy.1))]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (hp.bounds y hy.1).1)).trans
    (exp_bound hs hy)

lemma next_norm (hp : State f p) (hs : ‖s‖ ≤ M) {n : ℕ}
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) {A : ℝ}
    (h : ‖corr f s n (place f p y) - corr f s n (gap f)‖ ≤ A) :
    ‖term f s (n+1) p y‖ ≤ Real.exp (6*M) * p y * A := by
  rw [term,norm_mul,norm_mul,Complex.norm_of_nonneg (hp.bounds y hy.1).1]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_bound hs hy) (hp.bounds y hy.1).1)
    h (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (hp.bounds y hy.1).1)

lemma total {F : ℝ → ℂ} {C : ℝ} (h : ∀ y ∈ Set.Icc (0:ℝ) 6, ‖F y‖ ≤ C) :
    ‖∫ y in Set.Icc (0:ℝ) 6, F y‖ ≤ C * 6 := by
  simpa [Real.volume_real_Icc] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top h

/-- At fixed order the integrand is uniformly bounded over states on every disk. -/
lemma disk (hf : Law f) (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, ∀ (p : ℝ → ℝ), State f p → ∀ s : ℂ, ‖s‖ ≤ M →
      ∀ y ∈ Set.Icc (0:ℝ) 6, ‖term f s n p y‖ ≤ C := by
  induction n with
  | zero => exact ⟨_,fun _ hp _ hs _ hy => first_norm hf hp hs hy⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨Real.exp (6*M)*(C*6+C*6),?_⟩
    intro p hp s hs y hy
    have hu (v) (hv : State f v) : ‖corr f s n v‖ ≤ C*6 := by
      rw [value]
      exact total (hC v hv s hs)
    have ht := (norm_sub_le (corr f s n (place f p y)) (corr f s n (gap f))).trans
      (add_le_add (hu _ (hp.next hf hy.1)) (hu _ (gap_state hf)))
    exact (next_norm hp hs hy ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le (hp.le hf hy.1))
        ((norm_nonneg _).trans ht))

lemma term_int (hf : Law f) (hp : State f p) (s : ℂ) (n : ℕ) :
    IntegrableOn (term f s n p) (Set.Icc (0:ℝ) 6) := by
  obtain ⟨C,hC⟩ := disk hf n ‖s‖
  refine Integrable.mono' (integrableOn_const (C := C) isCompact_Icc.measure_lt_top.ne)
    (term_meas hf hp s n).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Icc).mono (hC p hp s le_rfl)

end
end MayerRatios.Soft.Bounds
