module

public import MayerRatios.DecayWindow

@[expose] public section

namespace MayerRatios.Decay

open Finset
open scoped Classical
noncomputable section

variable {g A : ℝ} {n m : ℕ} {u v : ℕ → ℝ}

private lemma log_curvature (hu : ∀ j, 0 < u j) (hg : 0 < g)
    (h : u (n+1)^2 ≤ Real.exp (A / (n+1:ℝ)) * u n * u (n+2)) :
    let w := fun j => -Real.log (u j / g^j)
    w (n+2) - w (n+1) ≤ w (n+1) - w n + A / (n+1:ℝ) := by
  have hl := Real.log_le_log (pow_pos (hu (n+1)) 2) h
  rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (hu n)).ne' (hu _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hu n).ne',Real.log_exp] at hl
  simp only [Real.log_div (hu _).ne' (pow_pos hg _).ne',Real.log_pow]
  push_cast at hl ⊢
  linarith

private lemma local_sum (hv : ∀ j, 0 < v j)
    (hl : ∀ k m, ∑ j ∈ range m, v (k+j) ≤ 20 * Real.sqrt m)
    (hm : 0 < m) {k : ℕ} (h : ∀ j, j < m → -Real.log (v (k+j)) ≤ -Real.log (v n) + 2*A) :
    v n * Real.sqrt m ≤ 20 * Real.exp (2*A) := by
  have h₁ : ∑ _j ∈ range m, v n ≤ ∑ j ∈ range m, Real.exp (2*A) * v (k+j) := by
    refine sum_le_sum fun j hj => ?_
    rw [← Real.log_le_log_iff (hv _) (mul_pos (Real.exp_pos _) (hv _)),
      Real.log_mul (Real.exp_pos _).ne' (hv _).ne',Real.log_exp]
    linarith only [h j (mem_range.mp hj)]
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hl k m) (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt m by positivity)
  rw [mul_left_comm,← sq,Real.sq_sqrt (by positivity)]
  linarith only [h₂]

lemma pointwise (hv : ∀ j, 0 < v j)
    (hl : ∀ k m, ∑ j ∈ range m, v (k+j) ≤ 20 * Real.sqrt m)
    (hA : 0 < A) {N : ℕ} (hn : 2*N+5 ≤ n)
    (hc : ∀ j, N ≤ j →
      let w := fun i => -Real.log (v i)
      w (j+2) - w (j+1) ≤ w (j+1) - w j + A / (j+1:ℝ)) :
    v n * Real.sqrt (Real.sqrt (n+1:ℝ)) ≤ 40 * Real.exp (2*A) := by
  let m := ⌊Real.sqrt (n+1:ℝ)⌋₊
  obtain ⟨hm,h₂,h₃,h₄⟩ := width (n := n) (by omega)
  let B := 2*A / (n+1:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  let w := fun i => -Real.log (v i)
  have hb : ∀ j, n-m ≤ j → w (j+2) - w (j+1) ≤ w (j+1) - w j + B := by
    intro j hj
    refine (hc j (by omega)).trans (add_le_add_right ?_ _)
    unfold B
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
    linarith only [mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1 ≤ 2*(j+1)) hA.le]
  obtain ⟨k,hk⟩ := nearby (show m ≤ n by omega) hB hb
  have ht : (m:ℝ)^2 * B ≤ 2*A := by
    refine (mul_le_mul_of_nonneg_right h₃ hB).trans ?_
    unfold B
    rw [mul_div_cancel₀ _ (by positivity)]
  have he := local_sum (A := A) (n := n) hv hl hm (k := k)
    (fun j hj => (hk j hj).trans (add_le_add_right ht _))
  exact (mul_le_mul_of_nonneg_left h₄ (hv n).le).trans (by linarith only [he])

end
end MayerRatios.Decay

namespace MayerRatios

/-- Pointwise decay at the radius, uniformly in the model. -/
theorem densityDecay :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ,
      rooted f n / growth f ^ n * Real.sqrt (Real.sqrt (n+1:ℝ)) ≤ K := by
  obtain ⟨A,hA,N,hc⟩ := curvature
  let C := Real.sqrt (Real.sqrt ((2:ℝ)*N+6))
  refine ⟨40 * Real.exp (2*A) + C,by unfold C; positivity,?_⟩
  intro d hd f hf n
  have hg : 0 < growth f := Real.exp_pos _
  have hu := (growthBounds hd hf).2.2.1
  have hp (j : ℕ) : 0 < rooted f j := zero_lt_one.trans_le (hu j).1
  by_cases hn : 2*N+5 ≤ n
  · refine le_trans ?_ (le_add_of_nonneg_right (by unfold C; positivity))
    exact Decay.pointwise (fun j => div_pos (hp j) (pow_pos hg j)) (localMass hd hf)
      hA hn (fun j hj => Decay.log_curvature hp hg (hc d hd f hf j hj))
  · have h : (n:ℝ) < 2*N+5 := by exact_mod_cast lt_of_not_ge hn
    have h₁ := (div_le_one (pow_pos hg n)).mpr (hu n).2
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₁).trans ?_
    exact (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith : (n:ℝ)+1 ≤ 2*N+6))).trans
      (le_add_of_nonneg_left (by positivity))

end MayerRatios
