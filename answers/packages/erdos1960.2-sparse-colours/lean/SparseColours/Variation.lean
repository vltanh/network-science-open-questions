module

public import SparseColours.Means

/-! Telescoping gains and the recurrence for a deleted star. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V E : Type*} [Fintype E]
variable (touch : V → E → Bool) (F G : Multiset E → ℝ)

omit [Fintype E] in
theorem censored_le {x y : Multiset E} (h : y ≤ x) (v : V) (a : E) :
    censored touch v a y ≤ a ::ₘ x := by
  unfold censored
  split
  · exact h.trans (Multiset.le_cons_self _ _)
  · exact Multiset.cons_le_cons _ h

theorem loss_nonneg (hF : Monotone F) (hG : ∀ x, 0 ≤ G x) (v : V)
    (t : ℕ) {x y : Multiset E} (h : y ≤ x) :
    0 ≤ loss touch F G v t x y := by
  induction t generalizing x y with
  | zero =>
    exact mul_nonneg (sub_nonneg.mpr (hF h)) (hG _)
  | succ t ih =>
    rw [loss]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hF h)) (draws_nonneg hG _ _))
      (avg_nonneg fun a => ih (censored_le touch h v a))

theorem loss_gain (hF : Monotone F) (aG : Antitone G) (v : V)
    (t : ℕ) {x y : Multiset E} (h : y ≤ x) (e : E) :
    loss touch F G v t (e ::ₘ x) y ≤ loss touch F G v t x y + gain F G e t x := by
  have aux {x y : Multiset E} (h : y ≤ x) (m : ℕ) :
      (F (e ::ₘ x) - F y) * draws G m (e ::ₘ x) ≤
      (F x - F y) * draws G m x +
      (F (e ::ₘ x) - F x) * draws G m (e ::ₘ x) := by
    have hc := mul_le_mul_of_nonneg_left
      (draws_anti aG m (Multiset.le_cons_self x e)) (sub_nonneg.mpr (hF h))
    linarith only [hc]
  induction t generalizing x y with
  | zero => exact aux h 0
  | succ t ih =>
    rw [loss, loss, gain, add_add_add_comm]
    apply add_le_add (aux h (t+1))
    rw [← avg_add]
    apply avg_le
    intro a
    rw [Multiset.cons_swap a e]
    exact ih (censored_le touch h v a)

theorem avg_gain (t : ℕ) (x : Multiset E) :
    avg (fun e => gain F G e t x) =
      draws (fun z => F z * G z) (t+1) x - F x * draws G (t+1) x := by
  induction t generalizing x with
  | zero =>
    simp only [gain, sub_mul, avg_sub, mul_avg, draws]
  | succ t ih =>
    simp only [gain, avg_add, sub_mul, avg_sub, mul_avg]
    rw [avg_comm (fun e a => gain F G e t (a ::ₘ x))]
    simp only [ih, avg_sub]
    simp only [draws]
    ring

theorem loss_step (hF : Monotone F) (hG : ∀ x, 0 ≤ G x) (aG : Antitone G)
    (v : V) (t : ℕ) (x : Multiset E) (e : E) :
    loss touch F G v t (e ::ₘ x) (censored touch v e x) ≤
      loss touch F G v t (e ::ₘ x) (e ::ₘ x) +
      hit touch v e * loss touch F G v t x x + hit touch v e * gain F G e t x := by
  by_cases h : touch v e = true
  · simp only [censored, hit, h, ite_true, one_mul]
    rw [add_assoc]
    exact (loss_gain touch F G hF aG v t (le_refl x) e).trans
      (le_add_of_nonneg_left (loss_nonneg touch F G hF hG v t le_rfl))
  · simp [censored, hit, h]

variable [Fintype V] {ρ : ℝ}

theorem star_recurrence (hF : Monotone F) (hG : ∀ x, 0 ≤ G x) (aG : Antitone G)
    (hv : ∀ v, avg (hit touch v) = ρ)
    (he : ∀ e, avg (fun v => hit touch v e) = ρ)
    (t : ℕ) (x : Multiset E) :
    starLoss touch F G (t+1) x ≤
      avg (fun e => starLoss touch F G t (e ::ₘ x)) + ρ * starLoss touch F G t x +
      ρ * (draws (fun z => F z * G z) (t+1) x - F x * draws G (t+1) x) := by
  unfold starLoss
  simp only [loss, sub_self, zero_mul, zero_add]
  refine (avg_le fun v => avg_le fun e => loss_step touch F G hF hG aG v t x e).trans ?_
  simp only [avg_add, avg_mul, hv, mul_avg]
  rw [avg_comm (fun v e => loss touch F G v t (e ::ₘ x) (e ::ₘ x)),
      avg_comm (fun v e => hit touch v e * gain F G e t x)]
  simp only [avg_mul, he, mul_avg, avg_gain]
  exact le_refl _

end

end SparseColours
