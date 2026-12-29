module

public import Band.Pack

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

/-- Tuple bounds in either order imply a sixth moment estimate. See `lem:sixth`. -/
theorem sixth {V Ω : Type} [Fintype V] [Fintype Ω]
    (B : Ω → V → ℕ) (u v : ℕ) (w : List V → V → ℝ) (b H : ℝ)
    (hw : ∀ p x, 0 ≤ w p x) (hb : 0 ≤ b) (hs : ∀ p, ∑ x, w p x ≤ b)
    (hr : 0 ≤ H) (σ : Equiv.Perm (Fin 6 → V))
    (ht : ∀ x : Fin 6 → V, (∑ o, ∏ i, delta (B o) u v (x i)) ≤
      H * (cost w [] x + cost w [] (σ x))) :
    (∑ o, link (B o) (u,v) ^ 6) ≤ 2*H*b^6 := by
  have hp := packing w b hw hb hs 6 []
  have he (o : Ω) : link (B o) (u,v) ^ 6 =
      ∑ x : Fin 6 → V, ∏ i, delta (B o) u v (x i) := by
    rw [← Fintype.sum_pow]
    simp [link, load, delta, sum_sub_distrib]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : Fin 6 → V, H * (cost w [] x + cost w [] (σ x)) :=
      sum_le_sum fun x _ => ht x
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, Equiv.sum_comp σ (cost w [])]
      linarith [mul_le_mul_of_nonneg_left hp hr]

end Band
