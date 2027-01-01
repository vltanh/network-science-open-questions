module

public import ReceiverTest.GraphMargins

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ}

def f (x : ℝ) := x * Real.log x

def fullValue (u v : Fin n → ℝ) (T : ℝ) :=
  (∑ i, f (u i)) + (∑ i, f (v i)) - f T - T

def senderValue (u : Fin n → ℝ) (T : ℝ) :=
  (∑ i, f (u i)) - T*Real.log n - T

lemma log_n (hn : 0 < n) : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast hn)

lemma log_power {x : ℝ} (hx : 0 < x) (k : ℕ) (h : x ≤ (n:ℝ)^k) :
    Real.log x ≤ k * Real.log n := by
  simpa only [Real.log_pow] using Real.log_le_log hx h

lemma f_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    f y - f x ≤ (1+Real.log y)*(y-x) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    unfold f
    linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ hx
  rw [sub_mul (y/x),div_mul_cancel₀ _ h.ne'] at h₂
  unfold f
  linarith

lemma f_perturb {x y : ℕ} (hx : (x : ℝ) ≤ (n:ℝ)^3)
    (hy : (y : ℝ) ≤ (n:ℝ)^3) :
    |f x - f y| ≤ (1+3*Real.log n)*|(x:ℝ)-y| := by
  have hb {a b : ℕ} (hab : b ≤ a) (ha : (a:ℝ) ≤ (n:ℝ)^3) :
      f a - f b ≤ (1+3*Real.log n)*((a:ℝ)-b) := by
    rcases hab.eq_or_lt with h|h
    · simp [h]
    have hp : (0 : ℝ) < a := by exact_mod_cast Nat.zero_lt_of_lt h
    apply le_trans (f_tangent (Nat.cast_nonneg b) hp)
    have h₁ : Real.log a ≤ 3 * Real.log n := by simpa using log_power hp 3 ha
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (by exact_mod_cast hab))
  have hf {a b : ℕ} (hab : b ≤ a) : f b ≤ f a := by
    by_cases hz : b = 0
    · rw [hz,Nat.cast_zero]
      by_cases he : a = 0
      · simp [he]
      have h₁ : (1:ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero he
      simpa [f] using mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg h₁)
    have h₁ : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero hz
    have h₂ : (b:ℝ) ≤ a := by exact_mod_cast hab
    exact mul_le_mul h₂ (Real.log_le_log (by linarith) h₂) (Real.log_nonneg h₁) (Nat.cast_nonneg _)
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf h)),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact hb h hx
  · rw [abs_sub_comm,abs_sub_comm (x:ℝ),abs_of_nonneg (sub_nonneg.mpr (hf h)),
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact hb h hy

lemma bit_sum (a : Fin n → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    (∑ i, a i) = 0 ∨ 1 ≤ ∑ i, a i := by
  by_cases h : ∀ i, a i = 0
  · exact Or.inl (sum_eq_zero fun i _ => h i)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Or.inr (((ha i).resolve_left hi).ge.trans
    (single_le_sum (f := a) (fun j _ => by rcases ha j with h|h <;> simp [h]) (mem_univ i)))

lemma f_compare {x y : ℝ} (hx : 0 ≤ x) (hy : y = 0 ∨ 1 ≤ y) (h : x ≤ y) :
    f x ≤ f y := by
  rcases hy with hy|hy
  · rw [le_antisymm h (by linarith)]
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]
    simpa [f] using mul_nonneg (by linarith : 0 ≤ y) (Real.log_nonneg hy)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hx h) hx.le).trans
    (mul_le_mul_of_nonneg_right h (Real.log_nonneg hy))

lemma f_nonneg {x : ℝ} (hx : x = 0 ∨ 1 ≤ x) : 0 ≤ f x := by
  simpa [f] using f_compare le_rfl hx (show 0 ≤ x by rcases hx with h|h <;> linarith)

lemma out_integral (A : Digraph n) (i : Fin n) : out A i = 0 ∨ 1 ≤ out A i :=
  bit_sum _ (bit A i)

lemma in_integral (A : Digraph n) (i : Fin n) : incoming A i = 0 ∨ 1 ≤ incoming A i :=
  bit_sum _ (fun j => bit A j i)

lemma uniform_value (u : Fin n → ℝ) (T : ℝ) (hn : 0 < n) (ht : 0 < T) :
    fullValue u (fun _ => T/n) T = senderValue u T := by
  have hp : (0:ℝ) < n := by positivity
  unfold fullValue senderValue
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, f, ← mul_assoc,
    mul_div_cancel₀ _ hp.ne', Real.log_div ht.ne' hp.ne', f]
  ring

end Margins

end ReceiverTest
