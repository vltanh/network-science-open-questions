module

public import SparseColours.TiltedTimes

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

open Real (exp log)
variable {E A : Type} [Fintype E] [Fintype A] [Nonempty E] [Nonempty A]

/-- Relative entropy cost at a single outcome. -/
def phi (y b : ℝ) := y * (log y - log b) - y + b

def entropy (f : A → ℝ) := avg (fun w => f w * log (f w)) - avg f * log (avg f)

lemma positive_mean {f : A → ℝ} (h : ∀ x, 0 < f x) : 0 < avg f := by
  unfold avg
  exact mul_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos))
    (sum_pos (fun i _ => h i) univ_nonempty)

lemma phi_exp (x y : ℝ) : phi (exp x) (exp y) = exp x * (x - y) - exp x + exp y := by
  simp only [phi,Real.log_exp]

lemma phi_support {y b : ℝ} (hy : 0 < y) (hb : 0 < b) (s : ℝ) :
    y * s + b * (1 - exp s) ≤ phi y b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s + log b - log y)) hy.le
  rw [Real.exp_sub,Real.exp_add,Real.exp_log hy,Real.exp_log hb,
    mul_div_cancel₀ _ hy.ne'] at h
  unfold phi
  linarith only [h]

lemma phi_nn {y b : ℝ} (hy : 0 < y) (hb : 0 < b) : 0 ≤ phi y b := by
  simpa using phi_support hy hb 0

lemma phi_shift (b x y : ℝ) :
    phi (exp (b + x)) (exp (b + y)) = exp b * phi (exp x) (exp y) := by
  rw [phi_exp,phi_exp,Real.exp_add,Real.exp_add]
  ring

lemma phi_avg {f g : A → ℝ} (hf : ∀ a, 0 < f a) (hg : ∀ a, 0 < g a) :
    phi (avg f) (avg g) ≤ avg (fun a => phi (f a) (g a)) := by
  have h := avg_le (fun a => phi_support (hf a) (hg a) (log (avg f) - log (avg g)))
  rw [avg_add,avg_mul,avg_mul,Real.exp_sub,Real.exp_log (positive_mean hf),
      Real.exp_log (positive_mean hg),mul_sub (avg g),mul_one,mul_div_cancel₀ _ (positive_mean hg).ne'] at h
  unfold phi at *
  linarith only [h]

lemma entropy_ref {f : A → ℝ} (hf : ∀ a, 0 < f a) {b : ℝ} (hb : 0 < b) :
    entropy f ≤ avg (fun a => phi (f a) b) := by
  have h := phi_nn (positive_mean hf) hb
  unfold entropy
  simp only [phi,mul_sub,avg_add,avg_sub,avg_mul,avg_const] at *
  linarith only [h]

lemma entropy_times {f : A → ℝ} (hf : ∀ a, 0 < f a) {b : ℝ} (hb : 0 < b) :
    entropy (fun a => b * f a) = b * entropy f := by
  simp only [entropy, mul_avg,Real.log_mul hb.ne' (positive_mean hf).ne',
    fun a => Real.log_mul hb.ne' (hf a).ne',mul_assoc,mul_add,avg_add,avg_mul]
  ring

lemma entropy_pair {f : E → A → ℝ} {g : A → ℝ} (hf : ∀ e a, 0 < f e a)
    (hg : ∀ a, 0 < g a) :
    avg (fun e => avg (fun a => f e a * log (f e a))) -
      avg (fun e => avg (f e)) * log (avg (fun e => avg (f e))) ≤
      avg (fun e => entropy (f e)) + avg (fun a => avg fun e => phi (f e a) (g a)) := by
  have h := (entropy_ref (fun e => positive_mean (hf e)) (positive_mean hg)).trans
    (avg_le (fun e => phi_avg (hf e) hg))
  rw [avg_comm (fun a e => phi (f e a) (g a))]
  simp only [entropy,avg_sub] at *
  linarith only [h]

lemma entropy_split {L : ℕ} {f : (Fin (L+1) → E) → ℝ} {y : E → (Fin L → E) → ℝ}
    {g : (Fin L → E) → ℝ} (hy : ∀ e a, 0 < y e a) (hg : ∀ a, 0 < g a)
    (he : ∀ e a, f ((Fin.consEquiv (fun _ : Fin (L+1) => E)) (e,a)) = y e a) :
    entropy f ≤ avg (fun e => entropy (y e)) +
      avg (fun a => avg fun e => phi (y e a) (g a)) := by
  unfold entropy
  rw [avg_prepend,avg_prepend f]
  simp only [he]
  exact entropy_pair hy hg

end SparseColours.Occ
