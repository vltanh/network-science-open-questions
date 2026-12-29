module

public import RankTilt.Stationary

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem rateDerivative {θ z : ℝ} (hθ : 0 < θ) (hz : 0 < z) :
    HasDerivAt (rate θ) (2 * (degreeMean z - θ) / (θ*z)) z := by
  have hp := series_pos 0 hz.le
  have h₁ := ((logDerivative hz.le).const_mul (2 / θ)).const_add
    (3 * Real.log θ - 3 + 2 * Real.log 2)
  have h₂ := ((hasDerivAt_id' z).log hz.ne').const_mul 2
  convert h₁.sub h₂ using 1
  · rfl
  · unfold degreeMean
    field_simp

theorem rateMinimum {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    rate (degreeMean w) w ≤ rate (degreeMean w) z := by
  have hd {t : ℝ} (ht : 0 < t) := rateDerivative (degreeMean_pos hw) ht
  rcases le_total z w with h | h
  · have hanti : StrictAntiOn (rate (degreeMean w)) (Set.Ioc 0 w) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc 0 w)
        (continuousOn_of_forall_continuousAt (fun _ hx => (hd hx.1).continuousAt))
      rw [interior_Ioc]
      intro t ht
      rw [(hd ht.1).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (meanIncreasing ht.1.le hw.le ht.2)))
        (mul_pos (degreeMean_pos hw) ht.1)
    exact hanti.antitoneOn ⟨hz, h⟩ ⟨hw, le_rfl⟩ h
  · have hmono : StrictMonoOn (rate (degreeMean w)) (Set.Ici w) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici w)
        (continuousOn_of_forall_continuousAt (fun _ hx => (hd (hw.trans_le hx)).continuousAt))
      rw [interior_Ici]
      intro t ht
      have hp := hw.trans ht
      rw [(hd hp).deriv]
      exact div_pos
        (mul_pos (by norm_num) (sub_pos.mpr (meanIncreasing hw.le hp.le ht)))
        (mul_pos (degreeMean_pos hw) hp)
    exact hmono.monotoneOn (show w ∈ Set.Ici w from le_rfl) h h

/-- Value at the minimizing parameter for the corresponding mean. -/
def diagonal (z : ℝ) : ℝ := rate (degreeMean z) z

theorem diagonalDerivative {z : ℝ} (hz : 0 < z) :
    HasDerivAt diagonal (meanSlope z * score z / degreeMean z ^ 2) z := by
  have hm := degreeMean_pos hz
  have hp := series_pos 0 hz.le
  have hd := meanDerivative hz.le
  have h₁ := (((hd.log hm.ne').const_mul 3).sub_const 3).add_const (2 * Real.log 2)
  have h₂ := ((hasDerivAt_const z (2:ℝ)).div hd hm.ne').mul (logDerivative hz.le)
  have h₃ := ((hasDerivAt_id' z).log hz.ne').const_mul 2
  convert (h₁.add h₂).sub h₃ using 1
  · rfl
  · simp only [Pi.div_apply, zero_mul, zero_sub]
    unfold score
    have he : z * series 1 z = degreeMean z * series 0 z :=
      (div_eq_iff hp.ne').mp rfl
    field_simp
    ring_nf
    nlinarith [congrArg (fun t => t * degreeMean z) he]

theorem diagonalMaximum {u z : ℝ} (hu : 0 < u)
    (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) (hz : 0 < z) :
    diagonal z ≤ diagonal u := by
  obtain ⟨hl, hr⟩ := score_sign_of_root hu hc
  rcases le_total z u with h | h
  · have hmono : StrictMonoOn diagonal (Set.Ioc 0 u) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc 0 u)
        (continuousOn_of_forall_continuousAt (fun _ hx => (diagonalDerivative hx.1).continuousAt))
      rw [interior_Ioc]
      intro t ht
      rw [(diagonalDerivative ht.1).deriv]
      exact div_pos (mul_pos (meanSlope_pos ht.1.le) (hl t ht.1 ht.2))
        (sq_pos_of_pos (degreeMean_pos ht.1))
    exact hmono.monotoneOn ⟨hz, h⟩ ⟨hu, le_rfl⟩ h
  · have hanti : StrictAntiOn diagonal (Set.Ici u) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici u)
        (continuousOn_of_forall_continuousAt
          (fun _ hx => (diagonalDerivative (hu.trans_le hx)).continuousAt))
      rw [interior_Ici]
      intro t ht
      have hp := hu.trans ht
      rw [(diagonalDerivative hp).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (meanSlope_pos hp.le) (hr t ht))
        (sq_pos_of_pos (degreeMean_pos hp))
    exact hanti.antitoneOn (show u ∈ Set.Ici u from le_rfl) h h

theorem diagonalRoot {u : ℝ} (hu : 0 < u)
    (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    diagonal u = -2 * Real.log (multiplier u) := by
  have hm := degreeMean_pos hu
  have hs := Real.sqrt_pos.mpr hm
  unfold diagonal rate multiplier
  rw [Real.log_div hu.ne' (by positivity), Real.log_mul (by positivity) hs.ne',
    Real.log_mul (by norm_num) hm.ne', Real.log_sqrt hm.le]
  have h : 2 / degreeMean u * Real.log (series 0 u) = 3 := by
    field_simp
    linarith
  rw [h]
  ring

/-- The supremum over means of the infimum over parameters is attained at the root. -/
theorem variational (u : ℝ) (hu : 0 < u)
    (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 < multiplier u ∧
    (∀ θ : ℝ, 0 < θ → ∃ z : ℝ, 0 < z ∧ rate θ z ≤ -2 * Real.log (multiplier u)) ∧
    (∀ z : ℝ, 0 < z → -2 * Real.log (multiplier u) ≤ rate (degreeMean u) z) := by
  have hm := degreeMean_pos hu
  refine ⟨by unfold multiplier; positivity, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨z, hz, rfl⟩ := meanSurjective hθ
    exact ⟨z, hz, (diagonalMaximum hu hc hz).trans_eq (diagonalRoot hu hc)⟩
  · intro z hz
    rw [← diagonalRoot hu hc]
    exact rateMinimum hu hz

/-- Uniformly negative rate below the threshold. -/
theorem subcritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    c < multiplier u ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, 0 < θ →
      ∃ z : ℝ, 0 < z ∧ 2 * Real.log c + rate θ z ≤ -ε := by
  obtain ⟨hp, hupp, hlo⟩ := variational u hu h
  rw [← Real.log_lt_log_iff hc hp]
  constructor
  · intro hlt
    refine ⟨2 * (Real.log (multiplier u) - Real.log c), by linarith, ?_⟩
    intro θ hθ
    obtain ⟨z, hz, hz'⟩ := hupp θ hθ
    exact ⟨z, hz, by linarith⟩
  · rintro ⟨ε, hε, hθ⟩
    obtain ⟨z, hz, hz'⟩ := hθ _ (degreeMean_pos hu)
    linarith [hlo z hz]

/-- A strictly positive rate above the threshold. -/
theorem supercritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    multiplier u < c ↔ ∃ θ : ℝ, 0 < θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, 0 < z →
      ε ≤ 2 * Real.log c + rate θ z := by
  obtain ⟨hp, hupp, hlo⟩ := variational u hu h
  rw [← Real.log_lt_log_iff hp hc]
  constructor
  · intro hlt
    exact ⟨_, degreeMean_pos hu, 2 * (Real.log c - Real.log (multiplier u)), by linarith,
      fun z hz => by linarith [hlo z hz]⟩
  · rintro ⟨θ, hθ, ε, hε, hz⟩
    obtain ⟨z, hz', hu'⟩ := hupp θ hθ
    linarith [hz z hz']

end RankTilt
