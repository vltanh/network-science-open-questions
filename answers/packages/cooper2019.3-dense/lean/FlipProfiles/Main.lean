module

public import FlipProfiles.Layers

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FlipProfiles

/-- A finite statistic with small likelihood error, `lem:stability`. -/
theorem stability {I : Type} [Fintype I] (p D : I → ℝ) (X : I → ℕ)
    (f : ℕ → ℝ) (r : ℕ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, r ≤ i → 1 ≤ f i) :
    |deficit p D - ∑ k ∈ range r, atom p X k * loss (f k)| ≤
      ∑ i, p i * |D i - f (X i)| := by
  have columns : (∑ k ∈ range r, atom p X k * loss (f k)) =
      ∑ i, p i * loss (f (X i)) := by
    simp only [atom, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i h
      have l := hf (X i) (le_of_not_gt (by simpa using h))
      simp [loss, max_eq_right (sub_nonpos.mpr l)]
  rw [columns, deficit, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- Limit profile from an overlap statistic, `thm:profile`. -/
theorem profile {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p D : ∀ n, I n → ℝ) (X : ∀ n, I n → ℕ)
    (f a : ℕ → ℝ) (r : ℕ) (hp : ∀ n i, 0 ≤ p n i)
    (hf : ∀ i, r ≤ i → 1 ≤ f i)
    (ha : ∀ k, Tendsto (fun n => atom (p n) (X n) k) atTop (𝓝 (a k)))
    (hd : Tendsto (fun n => ∑ i, p n i * |D n i - f (X n i)|) atTop (𝓝 0)) :
    Tendsto (fun n => deficit (p n) (D n)) atTop (𝓝 (∑ k ∈ range r, a k * loss (f k))) := by
  let F (n : ℕ) := ∑ k ∈ range r, atom (p n) (X n) k * loss (f k)
  let e (n : ℕ) := ∑ i, p n i * |D n i - f (X n i)|
  let L := ∑ k ∈ range r, a k * loss (f k)
  have hF : Tendsto F atTop (𝓝 L) :=
    tendsto_finsetSum _ (fun k _ => (ha k).mul tendsto_const_nhds)
  have he : Tendsto e atTop (𝓝 0) := hd
  have bound (n : ℕ) : |deficit (p n) (D n) - F n| ≤ e n :=
    stability (p n) (D n) (X n) f r (hp n) hf
  have h₁ : Tendsto (fun n => F n - e n) atTop (𝓝 L) := by
    simpa using hF.sub he
  have h₂ : Tendsto (fun n => F n + e n) atTop (𝓝 L) := by
    simpa using hF.add he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro n
    change F n - e n ≤ deficit (p n) (D n)
    linarith only [(abs_le.mp (bound n)).1]
  · intro n
    change deficit (p n) (D n) ≤ F n + e n
    linarith only [(abs_le.mp (bound n)).2]

end FlipProfiles
