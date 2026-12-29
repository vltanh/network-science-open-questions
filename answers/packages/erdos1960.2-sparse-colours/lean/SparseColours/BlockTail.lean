module

public import SparseColours.BlockDraws

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {u v D H : ℝ}

lemma blocks_lower (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (m : ℕ) (a b : ℝ) (G : ℕ → ℕ → ℝ)
    (h : ∀ i j : ℕ, D - (i-a:ℝ)^2 - (j-b:ℝ)^2 ≤ H * G i j) :
    D - (m*u-a)^2 - (m*v-b)^2 - 2*m*u*v ≤ H * blocks u v G m := by
  induction m generalizing a b G with
  | zero => simpa only [blocks,Nat.cast_zero,zero_mul,mul_zero,sub_zero] using h 0 0
  | succ m ih =>
    have hl := ih (a-1) b (fun i j => G (i+1) j) (by
      intro i j
      have hi := h (i+1) j
      rw [Nat.cast_succ] at hi
      convert hi using 1
      ring)
    have hr := ih a (b-1) (fun i j => G i (j+1)) (by
      intro i j
      have hi := h i (j+1)
      rw [Nat.cast_succ] at hi
      convert hi using 1
      ring)
    rw [blocks,Nat.cast_succ]
    have h' := add_le_add (mul_le_mul_of_nonneg_left hl hu) (mul_le_mul_of_nonneg_left hr hv)
    obtain rfl : v = 1-u := by linarith
    convert h' using 1 <;> ring

lemma blocks_good (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    {m : ℕ} (hD : 0 < D) (hsz : 4*(m:ℝ) ≤ D^2)
    (F G : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) (hG : ∀ j, 0 ≤ G j)
    (hl : ∀ i : ℕ, i ≤ m*u+D → 1/2 ≤ F i) (hr : ∀ j : ℕ, j ≤ m*v+D → 1/2 ≤ G j) :
    1/8 ≤ blocks u v (fun i j => F i * G j) m := by
  have h := blocks_lower (D := D^2) (H := 4 * D^2) hu hv hs m (m*u) (m*v)
    (fun i j => F i * G j) (by
      intro i j
      have nn := mul_nonneg (show 0 ≤ 4 * D^2 by positivity) (mul_nonneg (hF i) (hG j))
      by_cases hi : (i:ℝ) ≤ m*u+D
      · by_cases hj : (j:ℝ) ≤ m*v+D
        · have hh := mul_le_mul (hl i hi) (hr j hj) (by norm_num) (hF i)
          linarith only [sq_nonneg (i-m*u:ℝ),sq_nonneg (j-m*v:ℝ),
            mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
        exact le_trans (by
          nlinarith only [sq_nonneg (i-m*u:ℝ),show D^2 ≤ (j-m*v:ℝ)^2 from
            pow_le_pow_left₀ hD.le (by linarith) 2]) nn
      exact le_trans (by
        nlinarith only [sq_nonneg (j-m*v:ℝ),show D^2 ≤ (i-m*u:ℝ)^2 from
          pow_le_pow_left₀ hD.le (by linarith) 2]) nn)
  have ht : u*v ≤ 1 := by nlinarith [sq_nonneg (u-v)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*D^2 by positivity)
  exact le_trans (by linarith only [hsz,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)]) h

end SparseColours.Occ
