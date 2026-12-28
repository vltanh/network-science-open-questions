module

public import FlipComparison.Drift
public import FlipComparison.Pairs
public import FlipComparison.Marks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FlipComparison

private theorem mass {X : Type} [Fintype X] (P : X → X → ℝ)
    (hs : ∀ y, ∑ x, P x y = 1) (w : X → ℝ) :
    (∑ x, step P w x) = ∑ x, w x := by
  unfold step
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, hs, one_mul]

/-- Error of killing at all times including time zero, `lem:killed`. -/
theorem killed {X : Type} [Fintype X] (P : X → X → ℝ) (bad : X → Prop)
    (u v : ℕ → X → ℝ) (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ y, ∑ x, P x y = 1)
    (hu : ∀ x, 0 ≤ u 0 x) (h0 : ∀ x, v 0 x = if bad x then 0 else u 0 x)
    (hf : ∀ t x, u (t+1) x = step P (u t) x)
    (hv : ∀ t x, v (t+1) x = if bad x then 0 else step P (v t) x)
    (ε : ℝ) (he : ∀ t, (∑ x, if bad x then u t x else 0) ≤ ε) (t : ℕ) :
    (∀ x, 0 ≤ v t x ∧ v t x ≤ u t x) ∧ ∑ x, |u t x - v t x| ≤ (t+1:ℝ)*ε := by
  induction t with
  | zero =>
    constructor
    · intro x
      rw [h0]
      split <;> simp [hu]
    · simp only [Nat.cast_zero, zero_add, one_mul]
      apply le_trans _ (he 0)
      apply sum_le_sum
      intro i _
      rw [h0]
      split <;> simp [abs_of_nonneg (hu i)]
  | succ t ih =>
    have hpv (x : X) : 0 ≤ step P (v t) x :=
      sum_nonneg fun y _ => mul_nonneg (hp x y) (ih.1 y).1
    have hpu (x : X) : step P (v t) x ≤ u (t+1) x := by
      rw [hf]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih.1 y).2 (hp x y)
    have hdom (x : X) : 0 ≤ v (t+1) x ∧ v (t+1) x ≤ u (t+1) x := by
      rw [hv]
      split
      · exact ⟨le_rfl, (hpv x).trans (hpu x)⟩
      · exact ⟨hpv x, hpu x⟩
    refine ⟨hdom, ?_⟩
    have hi (x : X) :
        |u (t+1) x - v (t+1) x| ≤
          (if bad x then u (t+1) x else 0) + step P (fun y => |u t y - v t y|) x := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hdom x).2), hv]
      split
      · rw [sub_zero]
        exact le_add_of_nonneg_right (sum_nonneg fun y _ =>
          mul_nonneg (hp x y) (abs_nonneg _))
      · rw [zero_add, hf]
        unfold step
        rw [← sum_sub_distrib]
        apply sum_le_sum
        intro y _
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (hp x y)
    have hh := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_add_distrib, mass P hs] at hh
    rw [Nat.cast_succ]
    linarith [he (t+1), ih.2]

/-- A signed mass estimate for the Perron direction, `lem:perron`. -/
theorem perron {X : Type} [Fintype X] (x y r : X → ℝ) (a : ℝ)
    (hx : ∑ i, x i = 0) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, |x i|) ≤ 2 * ((∑ i, |x i - (a*y i + r i)|) + ∑ i, |r i|) := by
  let e (i : X) := |x i - (a*y i + r i)| + |r i|
  have ht (i : X) : |x i - a*y i| ≤ e i := by
    have h := abs_add_le (x i - (a*y i + r i)) (r i)
    rw [show x i - (a*y i + r i) + r i = x i - a*y i by ring] at h
    exact h
  rw [← sum_add_distrib]
  rcases le_total 0 a with h | h
  · have hi (i : X) : |x i| ≤ 2 * e i + x i := by
      have h₁ := (abs_le.mp (ht i)).1
      have h₂ := (abs_nonneg _).trans (ht i)
      have h₃ := mul_nonneg h (hy i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hh := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_add_distrib, ← mul_sum, hx, add_zero] at hh
    exact hh
  · have hi (i : X) : |x i| ≤ 2 * e i - x i := by
      have h₁ := (abs_le.mp (ht i)).2
      have h₂ := (abs_nonneg _).trans (ht i)
      have h₃ := mul_nonpos_of_nonpos_of_nonneg h (hy i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hh := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_sub_distrib, ← mul_sum, hx, sub_zero] at hh
    exact hh

end FlipComparison
