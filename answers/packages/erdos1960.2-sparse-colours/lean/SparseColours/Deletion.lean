module

public import SparseColours.Variation

/-! A finite star-deletion estimate for arbitrary increasing activity and decreasing survival. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (touch : V → E → Bool) (F G : Multiset E → ℝ)

omit [Fintype V] in
theorem partial_bound {ρ : ℝ} (hr : 0 ≤ ρ)
    (g : Multiset E → ℝ) (hg : ∀ x, 0 ≤ g x)
    (U : ℕ → Multiset E → ℝ) (h0 : ∀ x, U 0 x = draws g 1 x)
    (hs : ∀ t x, U (t+1) x ≤ avg (fun e => U t (e ::ₘ x)) + ρ * U t x)
    (T : ℕ) (x : Multiset E) :
    ∑ t ∈ Finset.range (T+1), U t x ≤
      (1+ρ)^T * ∑ t ∈ Finset.range (T+1), draws g (t+1) x := by
  induction T generalizing x with
  | zero => simp [h0]
  | succ T ih =>
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T+1)) => hs t x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← avg_sum _ (fun e t => U t (e ::ₘ x))] at h1
    have h2 := h1.trans (add_le_add
      (avg_le fun e => ih (e ::ₘ x)) (mul_le_mul_of_nonneg_left (ih x) hr))
    rw [mul_avg, avg_sum] at h2
    have h3 : (∑ t ∈ Finset.range (T+1), draws g (t+1) x) ≤
        ∑ t ∈ Finset.range (T+1+1), draws g (t+1) x := by
      conv_rhs => rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (draws_nonneg hg _ _)
    have h4 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1+ρ)^T by positivity)) hr
    have h5 := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ 1+ρ by linarith) (n := T))
      (draws_nonneg hg 1 x)
    have he : ∀ t, avg (fun e => draws g (t+1) (e ::ₘ x)) = draws g (t+1+1) x :=
      fun _ => rfl
    simp only [he] at h2
    rw [Finset.sum_range_succ', h0, pow_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    conv_rhs at h4 => rw [Finset.sum_range_succ']
    linarith only [h2, h4, h5]

theorem star_deletion {ρ : ℝ} (hr : 0 ≤ ρ) (hF : Monotone F) (hG : ∀ x, 0 ≤ G x)
    (aG : Antitone G) (nF : ∀ x, 0 ≤ F x)
    (hv : ∀ v, avg (hit touch v) = ρ)
    (he : ∀ e, avg (fun v => hit touch v e) = ρ)
    (T : ℕ) (x : Multiset E) :
    ∑ t ∈ Finset.range (T+1), starLoss touch F G t x ≤
      ((1+ρ)^T - 1) * ∑ t ∈ Finset.range (T+1), draws (fun z => F z * G z) (t+1) x := by
  let g := fun z => F z * G z
  let U := fun t z => starLoss touch F G t z + draws g (t+1) z
  have h0 : ∀ z, U 0 z = draws g 1 z := by
    intro z
    simp [U, starLoss, loss]
  have hs : ∀ t z, U (t+1) z ≤ avg (fun e => U t (e ::ₘ z)) + ρ * U t z := by
    intro t z
    have h := star_recurrence touch F G hF hG aG hv he t z
    have hdrop := mul_nonneg hr (mul_nonneg (nF z) (draws_nonneg hG (t+1) z))
    dsimp only [U]
    rw [avg_add, draws]
    unfold g
    linarith only [h, hdrop]
  have h := partial_bound hr g (fun z => mul_nonneg (nF z) (hG z)) U h0 hs T x
  dsimp only [U, g] at h
  rw [Finset.sum_add_distrib] at h
  linarith only [h]

end

end SparseColours
