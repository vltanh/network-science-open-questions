module

public import DenseMoments.Root

@[expose] public section
open Finset Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace DenseMoments


/-- Cancellation of the mean-degree powers in the tilted weight. See `lem:scaling`. -/
theorem scaling (m n i j e : ℕ) (h : n + e = m + i + j)
    (c : ℝ) (hc : c * n = 2*(m:ℝ)) :
    (2:ℝ)^m * c^i * c^j * (n:ℝ)^e * (m:ℝ)^m * (n:ℝ)^n =
      (n:ℝ)^(2*m) * (n:ℝ)^i * (n:ℝ)^j * c^e * c^n := by
  calc
    _ = (2*(m:ℝ))^m * c^i * c^j * (n:ℝ)^(n+e) := by rw [mul_pow, pow_add]; ring
    _ = (n:ℝ)^m * c^(m+i+j) * (n:ℝ)^(n+e) := by rw [← hc, mul_pow, pow_add, pow_add]; ring
    _ = _ := by
      rw [← h, show (n:ℝ)^(n+e) = (n:ℝ)^(m+i+j) by rw [h]]
      simp only [pow_add, two_mul]
      ring

/-- The tilted degree and size sums have the required centers. See `lem:balance`. -/
theorem balance (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0) :
    2*edges c q = (c-q)*(1-q/c-(c-q)*q/c) ∧
    trees c q / (1-q/2) + vertices c q / (1-q) + edges c q * q/(1-q)^2 = 1 := by
  have hq : 2-q ≠ 0 := by intro h; apply hy; linarith
  unfold trees vertices missing edges
  constructor <;> field_simp
  ring

/-- Fourier integration of the limiting Gaussian under an integrable envelope. See `thm:fourier`. -/
theorem fourier (F : ℕ → ℝ → ℂ) (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hu : ∀ n x, ‖F n x‖ ≤ Real.exp (-a*x^2))
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (phase b t x))) :
    Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (((Real.pi:ℂ)/b)^(1/2:ℂ) * Complex.exp (-(t:ℂ)^2/(4*b)))) := by
  have hi := tendsto_integral_of_dominated_convergence
    (f := phase b t) _ hm (integrable_exp_neg_mul_sq ha)
    (fun n => Eventually.of_forall (hu n)) (Eventually.of_forall hp)
  rw [← fourierIntegral_gaussian (b := (b:ℂ)) (by simpa) (t:ℂ)]
  exact hi

end DenseMoments
