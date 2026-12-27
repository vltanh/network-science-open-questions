module

public import SparseColours.Arcs
public import SparseColours.WindowDefs

/-! Tail and separation estimates for finite mixtures with bounded centre moments. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical
open Filter Topology

noncomputable section

variable {A : Type*} [Fintype A] [Nonempty A]
variable {F : ℝ → ℝ} {C : ℝ}

theorem avg_guard (z g : A → ℝ) (hz : avg (fun a => (z a)^2) ≤ C)
    {K b : ℝ} (hk : 0 < K) (hb : 0 ≤ b)
    (hg : ∀ a, 0 ≤ g a) (hl : ∀ a, |z a| ≤ K → b ≤ g a) :
    b * (1 - C / K^2) ≤ avg g := by
  have ht : ∀ a, b * (1 - (z a)^2 * (K^2)⁻¹) ≤ g a := by
    intro a
    by_cases h : |z a| ≤ K
    · have hn : 0 ≤ (z a)^2 * (K^2)⁻¹ := by positivity
      exact (mul_le_of_le_one_right hb (sub_le_self _ hn)).trans (hl a h)
    · have hl' : 1 ≤ (z a)^2 * (K^2)⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (one_le_div (by positivity : 0 < K^2)).mpr
        nlinarith only [sq_abs (z a), not_le.mp h, hk]
      exact (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hl')).trans (hg a)
  have h := avg_le ht
  rw [mul_avg, avg_sub, avg_const, avg_mul] at h
  rw [div_eq_mul_inv]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hz (by positivity)) 1) hb) h

theorem mix_flip (hF : WindowKernel F) (z : A → ℝ) (x : ℝ) :
    mix F (fun a => -z a) (-x) = 1 - mix F z x := by
  have h (a) : F (-x - -z a) = 1 - F (x - z a) := by
    rw [← hF.symmetric, neg_sub_neg, neg_sub]
  unfold mix
  simp_rw [h]
  rw [avg_sub, avg_const]

theorem mix_lower (hF : WindowKernel F) (z : A → ℝ) (hz : avg (fun a => (z a)^2) ≤ C)
    {K : ℝ} (hk : 0 < K) (x : ℝ) :
    F (x - K) * (1 - C / K^2) ≤ mix F z x := by
  apply avg_guard z _ hz hk (hF.pos _).le (fun _ => (hF.pos _).le)
  intro a h
  exact hF.strict.monotone (sub_le_sub_left (abs_le.mp h).2 x)

theorem mix_upper (hF : WindowKernel F) (z : A → ℝ) (hz : avg (fun a => (z a)^2) ≤ C)
    {K : ℝ} (hk : 0 < K) (x : ℝ) :
    mix F z x ≤ F (x + K) + C / K^2 := by
  have hz' : avg (fun a => (-z a)^2) ≤ C := by simpa only [neg_sq]
  have h := mix_lower hF _ hz' hk (-x)
  rw [mix_flip hF, show -x - K = -(x+K) by ring, hF.symmetric] at h
  have hp := mul_nonneg (hF.pos (x+K)).le
    (div_nonneg ((avg_nonneg fun a => sq_nonneg (z a)).trans hz) (sq_nonneg K))
  linarith

theorem mix_left_guard (hF : WindowKernel F) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ),
      avg (fun a => (z a)^2) ≤ C → ∀ x ≤ -M, mix F z x < ε := by
  let K := 1 + C / (ε / 2)
  have hk : 0 < K := by unfold K; positivity
  have ht : C / K^2 < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < K^2), ← div_lt_iff₀' (by positivity : 0 < ε/2)]
    unfold K
    nlinarith [sq_nonneg (C / (ε/2)), show 0 ≤ C / (ε/2) by positivity]
  obtain ⟨b, h⟩ := eventually_atBot.mp (hF.left.eventually_lt_const (half_pos hε))
  refine ⟨K + |b|, by positivity, ?_⟩
  intro A _ _ z hz x hx
  exact lt_of_le_of_lt (mix_upper hF z hz hk x)
    (by linarith [h (x+K) (by linarith [neg_le_abs b])])

theorem mix_separation (hF : WindowKernel F) (hC : 0 ≤ C) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ ∀ {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ),
      avg (fun a => (z a)^2) ≤ C → ∀ x y : ℝ, |y| ≤ M → y + ε ≤ x →
        b ≤ mix F z x - mix F z y := by
  let K := C + 1
  have hk : 0 < K := by unfold K; positivity
  have hk' : 0 < 1 - C / K^2 := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < K^2)]
    unfold K
    nlinarith [sq_nonneg C]
  let g := fun t => F (t + ε) - F t
  have hc : Continuous g := (hF.continuous.comp (continuous_id.add continuous_const)).sub
    hF.continuous
  have hn : (Set.Icc (-(M + K)) (M + K)).Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  have hg : 0 < g t := sub_pos.mpr (hF.strict (lt_add_of_pos_right _ hε))
  refine ⟨g t * (1 - C / K^2), mul_pos hg hk', ?_⟩
  intro A _ _ z hz x y hy hx
  unfold mix
  rw [← avg_sub]
  apply avg_guard z _ hz hk hg.le
  · intro a
    exact sub_nonneg.mpr (hF.strict.monotone (by linarith))
  · intro a ha
    have hi : y - z a ∈ Set.Icc (-(M+K)) (M+K) := by
      rw [abs_le] at ha hy
      constructor <;> linarith
    exact (ht hi).trans (sub_le_sub (hF.strict.monotone (show y - z a + ε ≤ x - z a by linarith)) le_rfl)

theorem mix_lip {d : ℝ} (hd : ∀ x y, |F x - F y| ≤ d * |x - y|)
    (z : A → ℝ) (x y : ℝ) : |mix F z x - mix F z y| ≤ d * |x - y| := by
  have h (a : A) :
      -(d * |x - y|) ≤ F (x - z a) - F (y - z a) ∧
      F (x - z a) - F (y - z a) ≤ d * |x - y| := by
    simpa only [sub_sub_sub_cancel_right] using abs_le.mp (hd (x-z a) (y-z a))
  unfold mix
  rw [← avg_sub, abs_le]
  constructor
  · simpa only [avg_const] using avg_le (fun a => (h a).1)
  · simpa only [avg_const] using avg_le (fun a => (h a).2)

end

end SparseColours
