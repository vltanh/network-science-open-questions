module

public import ReceiverTest.ProjectedLimits

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Projection

lemma logMean_bounds (d : ℝ) (hd : 0 < d) :
    0 ≤ logMean d ∧ logMean d ≤ d := by
  have h (k : ℕ) : 0 ≤ Real.log ((k:ℝ)+1) ∧ Real.log ((k:ℝ)+1) ≤ k :=
    ⟨Real.log_nonneg (by simp),by
      simpa using Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < k+1)⟩
  exact ⟨tsum_nonneg (fun k => mul_nonneg (prob_nonneg d hd k) (h k).1),
    hasSum_le (fun k => mul_le_mul_of_nonneg_left (h k).2 (prob_nonneg d hd k))
      (poissonMean d hd).2.2.1.hasSum (prob_first d hd)⟩

lemma step_bounds (d : ℝ) (hd : 0 < d) :
    0 ≤ deriv logMean d ∧ deriv logMean d ≤ 1 := by
  have h (k : ℕ) : 0 ≤ logStep k ∧ logStep k ≤ 1 := by
    have hp : 0 < (k:ℝ)+1 := by positivity
    have hq : 0 < (k:ℝ)+2 := by positivity
    rw [logStep,← Real.log_div hq.ne' hp.ne']
    exact ⟨Real.log_nonneg ((one_le_div hp).mpr (by linarith)),
      (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans (by
        rw [sub_le_iff_le_add,div_le_iff₀ hp]
        linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hs := (logMean_deriv d hd).2
  refine ⟨?_,hasSum_le (fun k => mul_le_of_le_one_right (prob_nonneg d hd k) (h k).2)
    hs (poissonMean d hd).1⟩
  rw [← hs.tsum_eq]
  exact tsum_nonneg (fun k => mul_nonneg (prob_nonneg d hd k) (h k).1)

lemma count_bounds (d : ℝ) (hd : 0 < d) :
    |countMoment d| ≤ d^2 ∧ |deriv countMoment d| ≤ 2*d := by
  obtain ⟨hl,hu⟩ := logMean_bounds d hd
  obtain ⟨hl',hu'⟩ := step_bounds d hd
  rw [count_eq d hd,(count_deriv d hd).deriv,abs_of_nonneg (by positivity : 0 ≤ d*logMean d),
    abs_of_nonneg (by positivity : 0 ≤ logMean d + d*deriv logMean d)]
  constructor <;> nlinarith

private lemma third_dom (k : ℕ) (d : ℝ) (hd : 0 < d) :
    |k * Real.log (k:ℝ)|^3 ≤ 64*(((k:ℝ)-d)^6 + d^6) := by
  have h₁ : |k * Real.log (k:ℝ)|^3 ≤ (k:ℝ)^6 := by
    by_cases hk : k = 0
    · simp [hk]
    have hp : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
    have hl : Real.log (k:ℝ) ≤ k := (Real.log_le_sub_one_of_pos (by positivity)).trans
      (sub_le_self _ zero_le_one)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp))]
    apply (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) 3).trans_eq
    ring
  apply h₁.trans
  rcases le_total (k:ℝ) (2*d) with h|h
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 6).trans (by
      linarith only [show 0 ≤ ((k:ℝ)-d)^6 by positivity])
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (k:ℝ) ≤ 2*((k:ℝ)-d) by linarith) 6).trans
    (by linarith only [show 0 ≤ d^6 by positivity])

private lemma third_sum (d : ℝ) (hd : 0 < d) :
    Summable (fun k : ℕ => prob d k * |k * Real.log (k:ℝ)|^3) := by
  have h := (((central_moments d hd).2.2.add ((poissonMean d hd).1.mul_right (d^6))).mul_left 64)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (prob_nonneg d hd k) (by positivity))
    (fun k => (mul_le_mul_of_nonneg_left (third_dom k d hd) (prob_nonneg d hd k)).trans_eq ?_)
    h.summable
  ring

lemma count_third (B : ℝ) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, 0 < d → d ≤ B →
      ∃ b ≤ K*d^2, HasSum (fun k : ℕ => prob d k * |k * Real.log (k:ℝ)|^3) b := by
  let f := fun k : ℕ => |k * Real.log (k:ℝ)|^3
  have hs : Summable (fun k : ℕ => prob B k * f k) := third_sum B (by linarith)
  have hu := ((summable_nat_add_iff 2).mpr hs).norm.mul_left (Real.exp B)
  let z := ∑' k, Real.exp B * ‖prob B (k+2) * f (k+2)‖
  refine ⟨|z|+1,by positivity,?_⟩
  intro d hd hdb
  let b := ∑' k, prob d k * f k
  have hb : HasSum (fun k => prob d k * f k) b := (third_sum d hd).hasSum
  have h₀ : ∀ k < 2, f k = 0 := by intro k hk; unfold f;rw [count_zero k hk];norm_num
  have h : ‖b / d^2‖ ≤ z := (series_div f 2 h₀ d b hd hb).norm_le_of_bounded hu.hasSum
    (fun k => series_majorant f 2 k B d hB hd.le hdb)
  rw [Real.norm_eq_abs] at h
  exact ⟨b,(div_le_iff₀ (by positivity : 0 < d^2)).mp
    ((le_abs_self _).trans (h.trans ((le_abs_self _).trans (by linarith)))),hb⟩

private lemma third_point (u m b w : ℝ) :
    |2*(u-m-b*w)|^3 ≤ 216*(|u|^3+|m|^3+|b|^3*(w^2+w^4)) := by
  let M := max (max |u| |m|) |b*w|
  have hu : |u| ≤ M := le_max_of_le_left (le_max_left _ _)
  have hm : |m| ≤ M := le_max_of_le_left (le_max_right _ _)
  have hb : |b*w| ≤ M := le_max_right _ _
  have h : |2*(u-m-b*w)| ≤ 6*M := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith [abs_sub (u-m) (b*w),abs_sub u m]
  apply (pow_le_pow_left₀ (abs_nonneg _) h 3).trans
  have ha : |b*w|^3 ≤ |b|^3*(w^2+w^4) := by
    rw [abs_mul,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₂ := sq_abs w
    have h₄ : |w|^4 = w^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]
    rw [← h₂,← h₄]
    rcases le_total |w| 1 with hw|hw
    · linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg |w|),show 0 ≤ |w|^4 by positivity]
    · linarith [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ |w|^3),sq_nonneg |w|]
  have hu' : 0 ≤ |u|^3 := by positivity
  have hm' : 0 ≤ |m|^3 := by positivity
  have hb' : 0 ≤ |b*w|^3 := by positivity
  rcases (show M = |u| ∨ M = |m| ∨ M = |b*w| by
    unfold M
    rcases max_choice (max |u| |m|) |b*w| with hM|hM
    · rw [hM];exact (max_choice |u| |m|).imp_right Or.inl
    · exact Or.inr (Or.inr hM)) with hM|hM|hM <;>
    rw [hM] <;> linarith only [hu',hm',hb',ha]

lemma third_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ B → ∀ β : ℝ,
      ∃ b ≤ C*(d^2+d*|β|^3), HasSum (fun k : ℕ =>
        prob d k * |2*(k*Real.log (k:ℝ)-countMoment d-β*((k:ℝ)-d))|^3) b := by
  obtain ⟨K,hK,h⟩ := count_third B hB
  have hB' : 0 < B := by linarith
  refine ⟨216*((K+B^4)+(2+3*B)),by positivity,?_⟩
  intro d hd hdb β
  obtain ⟨b,hb,hs⟩ := h d hd hdb
  have h₁ := (((hs.add ((poissonMean d hd).1.mul_right (|countMoment d|^3))).add
    (((central_moments d hd).1.add (central_moments d hd).2.1).mul_right (|β|^3))).mul_left 216)
  have he (k : ℕ) := (mul_le_mul_of_nonneg_left
    (third_point (k*Real.log (k:ℝ)) (countMoment d) β ((k:ℝ)-d)) (prob_nonneg d hd k))
  have le (k : ℕ) :
      prob d k * |2*(k*Real.log (k:ℝ)-countMoment d-β*((k:ℝ)-d))|^3 ≤
      216*(prob d k * |k*Real.log (k:ℝ)|^3 + prob d k * |countMoment d|^3 +
        (prob d k * ((k:ℝ)-d)^2 + prob d k * ((k:ℝ)-d)^4)*|β|^3) :=
    (he k).trans_eq (by ring)
  have h₂ := (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (prob_nonneg d hd k) (by positivity)) le h₁.summable).hasSum
  refine ⟨_,(hasSum_le le h₂ h₁).trans ?_, h₂⟩
  have hμ : |countMoment d|^3 ≤ B^4*d^2 := by
    apply (pow_le_pow_left₀ (abs_nonneg _) (count_bounds d hd).1 3).trans
    rw [show (d^2)^3 = d^4*d^2 by ring]
    gcongr
  have h₃ := mul_le_mul_of_nonneg_right (show d+(3*d^2+d) ≤ (2+3*B)*d by nlinarith)
    (by positivity : 0 ≤ |β|^3)
  linarith only [hb,hμ,h₃,show 0 ≤ (K+B^4)*d*|β|^3 by positivity,
    show 0 ≤ (2+3*B)*d^2 by positivity]

lemma projected_third (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ B →
      ∃ b ≤ C*d^2, HasSum (fun k : ℕ =>
        prob d k * |D d k - phi d - deriv phi d*((k:ℝ)-d)|^3) b := by
  obtain ⟨C,hC,h⟩ := third_bound B hB
  refine ⟨C*(1+8*B^2),by positivity,?_⟩
  intro d hd hdb
  obtain ⟨b,hb,hs⟩ := h d hd hdb (deriv countMoment d)
  refine ⟨b,hb.trans ?_,hs.congr_fun fun k => by rw [residual d hd]⟩
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (count_bounds d hd).2 3) hd.le
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hdb 2) (sq_nonneg d)
  linarith only [h₁,h₂]

lemma known_third :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → Real.log d ≤ -1 →
      ∃ b ≤ C*d*|Real.log d|^3, HasSum (fun k : ℕ =>
        prob d k * |D d k - phi d|^3) b := by
  obtain ⟨C,hC,h⟩ := third_bound 1 le_rfl
  refine ⟨C*2,by positivity,?_⟩
  intro d hd hdb hl
  obtain ⟨b,hb,hs⟩ := h d hd hdb (1+Real.log d)
  refine ⟨b,hb.trans ?_,hs.congr_fun fun k => by rw [centered d hd]⟩
  have h₁ : 1 ≤ |Real.log d| := by rw [abs_of_nonpos (by linarith : Real.log d ≤ 0)]; linarith
  have h₂ : |1+Real.log d| ≤ |Real.log d| := by
    rw [abs_of_nonpos (by linarith : 1+Real.log d ≤ 0),
      abs_of_nonpos (by linarith : Real.log d ≤ 0)]
    linarith
  rw [mul_assoc C 2,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₂ 3) hd.le
  have h₄ := mul_le_mul_of_nonneg_left (hdb.trans (one_le_pow₀ (n := 3) h₁)) hd.le
  linarith only [h₃,h₄]

end Projection

end ReceiverTest
