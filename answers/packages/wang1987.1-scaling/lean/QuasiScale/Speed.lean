module

public import QuasiScale.Cycle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuasiScale


private lemma box (z : V) (r : ℝ) :
    ‖z‖ ≤ r ↔ (-r ≤ z.1 ∧ z.1 ≤ r) ∧ (-r ≤ z.2 ∧ z.2 ≤ r) := by
  simp [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]

private lemma norm_eq {z : V} (hz : cone z) : ‖z‖ = z.2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1,
    abs_of_pos hz.2.2, max_eq_right hz.2.1]

/-- A componentwise bound for the ordinary step with a small derivative error. See `lem:regular`. -/
theorem regularBound (z y : V) (h : ‖y - linear false z‖ ≤ 1/400 * ‖z‖) :
    ‖y‖ ≤ 31/40 * ‖z‖ := by
  have hz := (box z ‖z‖).mp le_rfl
  rw [box] at h ⊢
  simp [linear] at h
  rcases hz with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  rcases h with ⟨⟨a,b⟩,c,d⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- The quasi step preserves a cone and has two-sided bounds on it. See `lem:quasi`. -/
theorem quasiBound (z y : V) (hz : cone z) (h : ‖y - linear true z‖ ≤ 1/400 * ‖z‖) :
    cone y ∧ 39/50 * ‖z‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 93/100 * ‖z‖ := by
  rw [box, norm_eq hz] at h
  simp [linear] at h
  rcases h with ⟨⟨a,b⟩,c,d⟩
  have p := hz.1
  have q := hz.2.1
  have r := hz.2.2
  have hy : cone y := by
    refine ⟨?_,?_,?_⟩ <;> linarith
  rw [norm_eq hz, norm_eq hy]
  exact ⟨hy, by linarith, by linarith⟩

private lemma localError (fast : Bool) :
    ∀ᶠ z in nhds (0 : V), safe fast z ∧
      ‖cycle fast z - linear fast z‖ ≤ 1/400 * ‖z‖ := by
  obtain ⟨⟨l,hl,el⟩,e,h⟩ := derivative fast
  apply h.and
  simpa only [e, sub_zero, el] using hl.isLittleO.def (show (0:ℝ) < 1/400 by norm_num)

private lemma withinBall {z : V} {r b : ℝ} (k : ℕ) (hr : ‖z‖ < r) (hb : 0 ≤ b)
    (hc : b ≤ 1) : b^k * ‖z‖ < r :=
  lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb hc)) hr

/-- Every iterate stays admissible and satisfies the geometric estimates. See `thm:reversal`. -/
theorem reversal :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, cone z → ‖z‖ < r → ∀ k : ℕ,
      safe false (powers false z k) ∧ safe true (powers true z k) ∧
      ‖powers false z k‖ ≤ (31/40)^k * ‖z‖ ∧
      (39/50)^k * ‖z‖ ≤ ‖powers true z k‖ ∧
      ‖powers true z k‖ ≤ (93/100)^k * ‖z‖ := by
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp ((localError false).and (localError true))
  refine ⟨r,hr,?_⟩
  intro z hz hs k
  have steps (j : ℕ) :
      ‖powers false z j‖ ≤ (31/40)^j * ‖z‖ ∧ cone (powers true z j) ∧
      (39/50)^j * ‖z‖ ≤ ‖powers true z j‖ ∧
      ‖powers true z j‖ ≤ (93/100)^j * ‖z‖ := by
    induction j with
    | zero => simpa [powers] using hz
    | succ j ih =>
      obtain ⟨a,b,c,d⟩ := ih
      have u := H (y := powers false z j) (by
        rw [dist_zero_right]
        exact lt_of_le_of_lt a (withinBall j hs (by norm_num) (by norm_num)))
      have v := H (y := powers true z j) (by
        rw [dist_zero_right]
        exact lt_of_le_of_lt d (withinBall j hs (by norm_num) (by norm_num)))
      have e := regularBound _ _ u.1.2
      obtain ⟨f,g,h⟩ := quasiBound _ _ b v.2.2
      simp only [powers, Function.iterate_succ_apply', pow_succ'] at *
      refine ⟨?_, f, ?_, ?_⟩
      · linarith only [a,e]
      · linarith only [c,g]
      · linarith only [d,h]
  obtain ⟨a,_,c,d⟩ := steps k
  have u := H (y := powers false z k) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt a (withinBall k hs (by norm_num) (by norm_num)))
  have v := H (y := powers true z k) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt d (withinBall k hs (by norm_num) (by norm_num)))
  exact ⟨u.1.1,v.2.1,a,c,d⟩

/-- Both cycles converge and the ordinary error is little o of the quasi error. See `thm:slower`. -/
theorem slower :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, cone z → ‖z‖ < r →
      Filter.Tendsto (powers false z) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (powers true z) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => ‖powers false z k‖ / ‖powers true z k‖)
        Filter.atTop (nhds 0) := by
  obtain ⟨r,hr,H⟩ := reversal
  refine ⟨r,hr,?_⟩
  intro z hz hs
  have h := H z hz hs
  have p : 0 < ‖z‖ := by rw [norm_eq hz]; exact hz.2.2
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    tendsto_zero_iff_norm_tendsto_zero.mpr ?_, ?_⟩
  · apply squeeze_zero (fun k => norm_nonneg _) (fun k => (h k).2.2.1)
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 31/40)
        (by norm_num)).mul_const ‖z‖
  · apply squeeze_zero (fun k => norm_nonneg _) (fun k => (h k).2.2.2.2)
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 93/100)
        (by norm_num)).mul_const ‖z‖
  · refine squeeze_zero (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (31/40)/(39/50))
        (by norm_num))
    intro k
    have e := (h k).2.2.1
    have f := (h k).2.2.2.1
    rw [div_pow, ← mul_div_mul_right ((31/40:ℝ)^k) ((39/50:ℝ)^k) p.ne']
    exact div_le_div₀ (by positivity) e (by positivity) f

end QuasiScale
