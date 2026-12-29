module

public import LabelShift.Exchange

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelShift

variable {V : Type}

variable {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]

omit [Fintype E] [Fintype J] in
private theorem route (τ : E → Equiv.Perm Ω) (ρ : J → Equiv.Perm Ω)
    (σ : J → I → E) (π : J → I → Equiv.Perm Ω) (f : Ω → ℝ)
    (hr : Routes τ ρ σ π) (j : J) :
    cost (ρ j) f ≤ Fintype.card I * (∑ i, cost (τ (σ j i)) f) := by
  have h (x : Ω) : jump (ρ j) f x ^ 2 ≤
      Fintype.card I * (∑ i, jump (τ (σ j i)) f (π j i x) ^ 2) := by
    rw [hr f j x]
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ))
      (fun i => jump (τ (σ j i)) f (π j i x))
  have g := sum_le_sum (s := univ) fun x _ => h x
  have u (i : I) : (∑ x, jump (τ (σ j i)) f (π j i x) ^ 2) =
      ∑ x, jump (τ (σ j i)) f x ^ 2 :=
    Equiv.sum_comp (π j i) (fun x => jump (τ (σ j i)) f x ^ 2)
  rw [← mul_sum, sum_comm] at g
  simp_rw [u] at g
  unfold cost
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right g (by positivity)

private theorem collect (σ : J → I → E) (v : E → ℝ) :
    (∑ e, load σ e * v e) = ∑ j, Fintype.card I * (∑ i, v (σ j i)) := by
  simp only [load, mul_assoc, sum_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp

/-- Comparison by exchange words. See `lem:paths`. -/
theorem congestion {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]
    (τ : E → Equiv.Perm Ω) (ρ : J → Equiv.Perm Ω) (σ : J → I → E)
    (π : J → I → Equiv.Perm Ω) (w : E → ℝ) (C : ℝ) (f : Ω → ℝ)
    (hr : Routes τ ρ σ π) (hc : ∀ e, load σ e ≤ C * w e) :
    form ρ (fun _ => 1) f ≤ C * form τ w f := by
  trans ∑ j, Fintype.card I * (∑ i, cost (τ (σ j i)) f)
  · apply sum_le_sum
    intro j _
    simpa using route τ ρ σ π f hr j
  rw [← collect σ (fun e => cost (τ e) f), form, mul_sum]
  apply sum_le_sum
  intro e _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc e) (by unfold cost; positivity)

/-- A signed path estimate for a covering family of odd walks. See `lem:odd`. -/
theorem obstruction {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]
    (σ : J → I → E) (π : J → I → Equiv.Perm Ω) (w : E → ℝ) (p C : ℝ)
    (f : Ω → ℝ) (g : E → Ω → ℝ) (a : J → I → Ω → ℝ) (t : J → Ω → ℝ)
    (ht : ∀ x, 4 * p * f x ^ 2 ≤ ∑ j, t j x ^ 2)
    (ha : ∀ j i x, a j i x ^ 2 ≤ 1)
    (hr : ∀ j x, t j x = ∑ i, a j i x * g (σ j i) (π j i x))
    (hc : ∀ e, load σ e ≤ C * w e) :
    4 * p * (∑ x, f x ^ 2) ≤ C * (∑ e, w e * ∑ x, g e x ^ 2) := by
  have h (j : J) (x : Ω) : t j x ^ 2 ≤
      Fintype.card I * (∑ i, g (σ j i) (π j i x) ^ 2) := by
    have b : ∑ i, a j i x ^ 2 ≤ (Fintype.card I : ℝ) := by
      simpa using sum_le_sum (s := univ) fun i _ => ha j i x
    rw [hr j x]
    exact (sum_mul_sq_le_sq_mul_sq univ (fun i => a j i x)
      (fun i => g (σ j i) (π j i x))).trans (mul_le_mul_of_nonneg_right b (by positivity))
  let v := fun e => ∑ x, g e x ^ 2
  have u (j : J) (i : I) : (∑ x, g (σ j i) (π j i x) ^ 2) = v (σ j i) :=
    Equiv.sum_comp (π j i) (fun x => g (σ j i) x ^ 2)
  have r (j : J) : (∑ x, t j x ^ 2) ≤ Fintype.card I * (∑ i, v (σ j i)) := by
    have b := sum_le_sum (s := univ) fun x _ => h j x
    rw [← mul_sum, sum_comm] at b
    simp_rw [u] at b
    exact b
  have p₁ := sum_le_sum (s := univ) fun x _ => ht x
  rw [← mul_sum, sum_comm] at p₁
  refine p₁.trans ((sum_le_sum fun j _ => r j).trans ?_)
  rw [← collect σ v, mul_sum]
  apply sum_le_sum
  intro e _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc e) (by unfold v; positivity)

end LabelShift
