module

public import TreeOrder.Simulation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeOrder

variable {V : Type}

private lemma powerGap (t : ℝ) (ht : 0 < t) (hu : t < 1) (m n : ℕ) (hm : m + 2 ≤ n*2) :
    (t^n)^2 ≤ t^m * t^2 := by
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one ht.le hu.le hm

/-- Compare the experiments simultaneously at every nondegenerate reliability. See `thm:threshold`. -/
theorem threshold (h a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b < h) :
    (∀ t : ℝ, 0 < t → t < 1 → Forward (t^h) (t^(2*(h-a))) (t^(2*(h-b)))) ↔
      h + a ≤ 2*b := by
  constructor
  · intro hfull
    by_contra he
    let t := (1/2 : ℝ)
    have ht : 0 < t := by norm_num [t]
    have hu : t < 1 := by norm_num [t]
    let x := t^h
    let y := t^(2*(h-a))
    let w := t^(2*(h-b))
    have hx : 0 < x := pow_pos ht _
    have hy : 0 < y := pow_pos ht _
    have hw : y ≤ w := pow_le_pow_of_le_one ht.le hu.le (by omega)
    have hv : w < 1 := pow_lt_one₀ ht.le hu (by omega)
    have h₁ : x^2 ≤ y * t^2 := powerGap t ht hu _ _ (by omega)
    have h₂ : w^2 ≤ y * t^2 := powerGap t ht hu _ _ (by omega)
    have hf : x^2 < y := h₁.trans_lt (mul_lt_of_lt_one_right hy (pow_lt_one₀ ht.le hu (by decide)))
    have hd := necessary x y w hx hf hw hv (hfull t ht hu)
    have hl : x^2*(1+y-2*w) ≤ x^2 := mul_le_of_le_one_right (sq_nonneg x) (by linarith)
    have hq : t^2 = 1/4 := by norm_num [t]
    rw [hq] at h₁ h₂
    linarith only [h₁,h₂,hy,hd,hl]
  · intro he t ht hu
    apply simulation _ _ _ (pow_pos ht _)
    · exact (powerGap t ht hu _ _ (by omega)).trans_lt
        (mul_lt_of_lt_one_right (pow_pos ht _) (pow_lt_one₀ ht.le hu (by decide)))
    · exact pow_le_pow_of_le_one ht.le hu.le (by omega)
    · exact pow_lt_one₀ ht.le hu (by omega)
    · rw [← pow_mul]
      exact pow_le_pow_of_le_one ht.le hu.le (by omega)

end TreeOrder
