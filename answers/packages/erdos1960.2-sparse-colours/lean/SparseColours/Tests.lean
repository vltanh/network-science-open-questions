module

public import SparseColours.Window

/-! Limit tests for smoothed hitting-time distributions. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical
open Filter Topology

noncomputable section

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
variable {F : ℝ → ℝ} {C : ℝ} {z : ∀ n, Ω n → ℝ} {x y p : ℕ → ℝ}

omit [∀ n, Nonempty (Ω n)] in
theorem approx_iff {u : ℝ}
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 u) ↔ Tendsto (fun n => mix F (z n) (x n)) atTop (𝓝 u) := by
  constructor
  · intro hp
    simpa using hp.sub h
  · intro hx
    simpa using h.add hx

theorem left_test (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) :
    Tendsto (fun n => mix F (z n) (x n)) atTop (𝓝 0) ↔ Tendsto x atTop atBot := by
  constructor
  · intro hx
    rw [tendsto_atBot]
    intro b
    let K := C + 1
    have hk : 0 < K := by unfold K; positivity
    have hk' : 0 < 1 - C / K^2 := by
      apply sub_pos.mpr
      rw [div_lt_iff₀ (by positivity : 0 < K^2)]
      unfold K
      nlinarith [sq_nonneg C]
    filter_upwards [hx.eventually_lt_const (mul_pos (hF.pos (b-K)) hk')] with n hn
    by_contra! h
    exact hn.not_ge ((mul_le_mul_of_nonneg_right (hF.strict.monotone
      (show b-K ≤ x n-K by linarith)) hk'.le).trans (mix_lower hF _ (hz n) hk _))
  · intro hx
    rw [tendsto_order]
    constructor
    · exact fun a ha => Eventually.of_forall fun _ =>
        lt_of_lt_of_le ha (avg_nonneg fun _ => (hF.pos _).le)
    · intro ε hε
      obtain ⟨M, _, hm⟩ := mix_left_guard hF hC hε
      filter_upwards [tendsto_atBot.mp hx (-M)] with n hn
      exact hm _ (hz n) _ hn

theorem extreme_tests (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C)
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0)) :
    (Tendsto p atTop (𝓝 0) ↔ Tendsto x atTop atBot) ∧
      (Tendsto p atTop (𝓝 1) ↔ Tendsto x atTop atTop) := by
  refine ⟨(approx_iff h).trans (left_test hF hC hz), ?_⟩
  have hz' : ∀ n, avg (fun a => (-z n a)^2) ≤ C := by simpa only [neg_sq]
  have hr := left_test (x := fun n => -x n) (z := fun n a => -z n a) hF hC hz'
  simp only [mix_flip hF, tendsto_neg_atBot_iff] at hr
  rw [approx_iff h, ← hr]
  constructor <;> intro h' <;> simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h'

theorem bounded_centre {u : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (hu' : u < 1)
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 u)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, |y n| ≤ M := by
  obtain ⟨A, ha, h⟩ := mix_left_guard hF hC (half_pos hu)
  obtain ⟨B, hb, h'⟩ := mix_left_guard hF hC (half_pos (sub_pos.mpr hu'))
  refine ⟨A+B, by positivity, ?_⟩
  filter_upwards [hy.eventually_const_lt (half_lt_self hu),
    hy.eventually_lt_const (show u < (1+u)/2 by linarith)] with n hn hn'
  apply abs_le.mpr
  constructor
  · by_contra! hbad
    have := h (z n) (hz n) (y n) (by linarith)
    linarith
  · by_contra! hbad
    have hneg : avg (fun a => (-z n a)^2) ≤ C := by simpa only [neg_sq] using hz n
    have := h' _ hneg (-y n) (by linarith)
    rw [mix_flip hF] at this
    linarith

theorem interior_test {u : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (hu' : u < 1)
    (h : Tendsto (fun n => p n - mix F (z n) (x n)) atTop (𝓝 0))
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 u)) :
    Tendsto p atTop (𝓝 u) ↔ Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
  rw [approx_iff h]
  constructor
  · intro hx
    have hd : Tendsto (fun n => mix F (z n) (x n) - mix F (z n) (y n)) atTop (𝓝 0) := by
      simpa using hx.sub hy
    obtain ⟨M, hM, hm⟩ := bounded_centre hF hC hz hu hu' hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b, hb, hb'⟩ := mix_separation hF hC hε (add_pos hM hε)
    filter_upwards [Metric.tendsto_nhds.mp hd b hb, hm] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_lt] at hn ⊢
    rw [abs_le] at hn'
    constructor
    · by_contra! hbad
      have hgap := hb' (z n) (hz n) (y n) (y n-ε)
        (abs_le.mpr (by constructor <;> linarith)) (by linarith)
      have hmono : mix F (z n) (x n) ≤ mix F (z n) (y n-ε) :=
        avg_le (fun i => hF.strict.monotone
          (show x n - z n i ≤ y n - ε - z n i by linarith))
      linarith
    · by_contra! hbad
      have hgap := hb' (z n) (hz n) (x n) (y n)
        (abs_le.mpr (by constructor <;> linarith)) (by linarith)
      linarith
  · intro hx
    obtain ⟨d, hd, hl⟩ := hF.bound
    have hdiff :
        Tendsto (fun n => mix F (z n) (x n) - mix F (z n) (y n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hx (ε/d) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero] at hn ⊢
      exact (mix_lip hl _ _ _).trans_lt ((lt_div_iff₀' hd).mp hn)
    simpa using hdiff.add hy

theorem quantile_gap {u v : ℝ} (hF : WindowKernel F) (hC : 0 ≤ C)
    (hz : ∀ n, avg (fun a => (z n a)^2) ≤ C) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hx : Tendsto (fun n => mix F (z n) (x n)) atTop (𝓝 u))
    (hy : Tendsto (fun n => mix F (z n) (y n)) atTop (𝓝 v)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ y n - x n ∧ y n - x n ≤ b := by
  obtain ⟨M, _, hm⟩ := bounded_centre hF hC hz hu (huv.trans hv) hx
  obtain ⟨K, _, hk⟩ := bounded_centre hF hC hz (hu.trans huv) hv hy
  obtain ⟨d, hd, hl⟩ := hF.bound
  have hp := sub_pos.mpr huv
  refine ⟨((v-u)/2)/d, K+M, by positivity, ?_⟩
  filter_upwards [hm, hk, (hy.sub hx).eventually_const_lt (half_lt_self hp)] with n hn hn' he
  rw [abs_le] at hn hn'
  refine ⟨?_, by linarith⟩
  have hyx : x n ≤ y n := by
    by_contra! hbad
    have ht : mix F (z n) (y n) ≤ mix F (z n) (x n) :=
      avg_le (fun i => hF.strict.monotone
        (show y n - z n i ≤ x n - z n i by linarith))
    linarith
  have hl' := mix_lip hl (z n) (y n) (x n)
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hl'
  exact (div_le_iff₀' hd).mpr (he.le.trans ((le_abs_self _).trans hl'))

end

end SparseColours
