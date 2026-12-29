module

public import RatioOrbit.Slopes

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RatioOrbit



lemma stepOrdered {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) {z : ℝ × ℝ} (hz : ordered z) :
    ordered (act a b c d z) :=
  ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hz.2),
    add_nonneg (mul_nonneg hc hz.1) (mul_nonneg hd hz.2)⟩

lemma endpointFirst (a b c d : ℝ) : orbit a b c d 1 = (a,c) := by
  simp [orbit, act]

lemma endpointSecond (a b c d : ℝ) : (orbit a b c d 2).2 = c*(a+d) := by
  rw [orbit, endpointFirst]
  simp only [act]
  ring

/-- Exact closed quadrant criterion for the orbit of the first axis. See `thm:weak`. -/
theorem weakTest (a b c d : ℝ) (h : b < 0 → 0 < c → a < d) :
    weakAll a b c d ↔ 0 ≤ a ∧
      (c = 0 ∨ (0 < c ∧ 0 ≤ b ∧ 0 ≤ a+d)) := by
  constructor
  · intro hw
    obtain ⟨ha, hc⟩ : 0 ≤ a ∧ 0 ≤ c := by
      simpa only [endpointFirst, ordered] using hw 1
    refine ⟨ha, ?_⟩
    rcases hc.eq_or_lt with he | hp
    · exact Or.inl he.symm
    right
    refine ⟨hp, le_of_not_gt (fun hneg => escape a b c d ha hneg hp (h hneg hp) hw), ?_⟩
    have hv := (hw 2).2
    rw [endpointSecond] at hv
    exact nonneg_of_mul_nonneg_right hv hp
  · rintro ⟨ha, hcase⟩ n
    rcases hcase with rfl | ⟨hc, hb, ht⟩
    · have hz : ∀ k, orbit a b 0 d k = (a^k,0) := by
        intro k
        induction k with
        | zero => simp [orbit]
        | succ k ih => simp [orbit, ih, act, pow_succ, mul_comm]
      rw [hz]
      exact ⟨pow_nonneg ha _, le_rfl⟩
    rcases le_or_gt 0 d with hd | hd
    · induction n with
      | zero => exact ⟨zero_le_one, le_rfl⟩
      | succ n ih => exact stepOrdered ha hb hc.le hd ih
    have hu : 0 ≤ b*c-a*d :=
      sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ha hd.le).trans (mul_nonneg hb hc.le))
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | one =>
      rw [endpointFirst]
      exact ⟨ha, hc.le⟩
    | more n h₀ h₁ =>
      rw [recurrence]
      exact ⟨add_nonneg (mul_nonneg ht h₁.1) (mul_nonneg hu h₀.1),
        add_nonneg (mul_nonneg ht h₁.2) (mul_nonneg hu h₀.2)⟩

/-- Exact open quadrant criterion after the initial instant. See `thm:strict`. -/
theorem strictTest (a b c d : ℝ) (h : b < 0 → 0 < c → a < d) :
    strictAll a b c d ↔ 0 < a ∧ 0 < c ∧ 0 ≤ b ∧ 0 < a+d := by
  constructor
  · intro hs
    have hw : weakAll a b c d := by
      rintro (_ | n)
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(hs n).1.le, (hs n).2.le⟩
    have hp := hs 0
    rw [endpointFirst] at hp
    have hh := (weakTest a b c d h).mp hw
    have hc : 0 < c := hp.2
    have hb := (hh.2.resolve_left hc.ne').2.1
    have ht := (hs 1).2
    rw [endpointSecond] at ht
    exact ⟨hp.1, hc, hb, pos_of_mul_pos_right ht hc.le⟩
  · rintro ⟨ha, hc, hb, ht⟩ n
    have hw := (weakTest a b c d h).mpr ⟨ha.le, Or.inr ⟨hc, hb, ht.le⟩⟩
    induction n with
    | zero =>
      rw [endpointFirst]
      exact ⟨ha, hc⟩
    | succ n ih =>
      rcases le_or_gt 0 d with hd | hd
      · rw [orbit]
        exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha ih.1) (mul_nonneg hb ih.2.le),
          add_pos_of_pos_of_nonneg (mul_pos hc ih.1) (mul_nonneg hd ih.2.le)⟩
      have hu : 0 ≤ b*c-a*d :=
        sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ha.le hd.le).trans (mul_nonneg hb hc.le))
      rw [recurrence]
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos ht ih.1) (mul_nonneg hu (hw n).1),
        add_pos_of_pos_of_nonneg (mul_pos ht ih.2) (mul_nonneg hu (hw n).2)⟩

end RatioOrbit
