module

public import SwapEnergy.Paths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwapEnergy

variable {V : Type}

variable [Fintype V]

private theorem mixed (f : Config V → ℝ) (a b : V → ℝ) (t : ℝ) (hb : ∀ i, 0 ≤ b i) :
    t^2 * pair (energy f) a a - 2*t * pair (energy f) a b ≤
      pair (energy f) (fun i => t*a i - b i) (fun i => t*a i - b i) := by
  have symm : pair (energy f) a b = pair (energy f) b a := by
    unfold pair
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [mul_comm (a i), energy_sym f i]
  have h : pair (energy f) (fun i => t*a i - b i) (fun i => t*a i - b i) =
      t^2 * pair (energy f) a a - t*pair (energy f) a b - t*pair (energy f) b a +
        pair (energy f) b b := by
    simp only [pair, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h, ← symm]
  linarith only [pair_nn f b hb]

private theorem difference (a b e : V → ℝ) (t d : ℝ)
    (ha : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (h2 : ∀ i, b i ≤ d) (he : ∀ i, 0 ≤ e i) (ht : 0 ≤ t) :
    row (fun i => (t * a i - b i)^2) e ≤ t^2 * row a e + d * row b e := by
  unfold row
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp only
  rw [← mul_assoc, ← mul_assoc d, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (he i)
  nlinarith only [mul_nonneg (mul_nonneg ht (ha i)) (hb i),
    mul_nonneg (sq_nonneg t) (mul_nonneg (ha i) (sub_nonneg.mpr (h1 i))),
    mul_nonneg (hb i) (sub_nonneg.mpr (h2 i))]

private theorem combine (d t A B U F : ℝ) (hd : 3 ≤ d) (ht : t = 3*(d+1)) (hb : 0 ≤ B)
    (h : 2 * (2 * (t*(d+1)) - (t*d - d^2)) * (t*A - B) + (t^2 * U - 2*t*F) ≤
      2 * (t*(d+1))^2 + 2 * (t^2*A + d*B)) :
    2 * factor d * A + t*U ≤ 2*t*(d+1)^2 + 2*F + t*B := by
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ hp
  have e : 0 ≤ t^2 - 2*t*(d+2) - 2*d^2 - 2*d := by
    rw [ht]
    nlinarith
  unfold factor
  rw [ht] at h e ⊢
  linarith only [h, mul_nonneg e hb]

private theorem local_bound (f : Config V → ℝ) (G : V → V → ℝ) (d t : ℝ)
    (hf : UnitMass f) (hd : 3 ≤ d) (hg : Regular G d) (ht : t = 3*(d+1)) (w : V) :
    2 * factor d * row (G w) (energy f w) + t * pair (energy f) (G w) (G w) ≤
    2*t*(d+1)^2 + 2*pair (energy f) (G w) (paths G w) + t * row (paths G w) (energy f w) := by
  let a := G w
  let b := paths G w
  let e := energy f w
  have hx : row (fun i => t*a i - b i) e = t * row a e - row b e := by
    simp only [row, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  have hm : (∑ i, (t*a i - b i)) = t*d - d^2 := by
    rw [sum_sub_distrib, ← mul_sum, hg.mass w, path_mass hg w]
  have h := square f w (fun i => t*a i - b i) (t*(d+1)) hf
  rw [hm, hx] at h
  apply combine _ _ _ _ _ _ hd ht (sum_nonneg fun i _ =>
    mul_nonneg (path_nn hg w i) (energy_nn f w i))
  have hy := difference a b e t d (hg.nn w) (hg.cap w) (path_nn hg w)
    (path_cap hg w) (energy_nn f w) (by linarith)
  exact (add_le_add le_rfl (mixed f a b t (path_nn hg w))).trans
    (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (by norm_num))))

/-- Comparison with the star estimate via weighted walks. See `thm:deficit`. -/
theorem deficit {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) :
    factor d * total G (energy f) ≤
      Fintype.card V * ((d+1)*factor d - saving d c) := by
  let t := 3*(d+1)
  have h := sum_le_sum (s := univ) fun w _ => local_bound f G d t hf hd hg rfl w
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, collect_two f hg] at h
  change 2 * factor d * total G (energy f) + t * total (paths G) (energy f) ≤
      _ + t * total (paths G) (energy f) at h
  unfold t at h
  have ht := triple f G d c hf hd hc hg hb
  unfold factor saving at *
  linarith only [h, ht]

end SwapEnergy
