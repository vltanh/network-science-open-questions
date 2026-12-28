module

public import DyadScore.Overlap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScore

variable {V : Type} [Fintype V]

/-- Exact expansion of the mutual count. See `lem:pairs`. -/
theorem expansion {V : Type} [Fintype V] (σ : Equiv.Perm V)
    (hs : Function.Involutive σ) (p z : V → ℝ) :
    pairs σ (fun i => p i + z i) =
      pairs σ p + dot (fun i => p (σ i)) z + pairs σ z := by
  have h : ∑ i, p i * z (σ i) = ∑ i, p (σ i) * z i := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [hs i]
  unfold pairs dot
  simp only [add_mul, mul_add, sum_add_distrib]
  rw [h]
  have h' : ∑ i, z i * p (σ i) = ∑ i, p (σ i) * z i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [h']
  ring

/-- Elimination of the fitted additive term from the profile score. See `thm:fitted`. -/
theorem fitted {V : Type} [Fintype V] (σ : Equiv.Perm V)
    (hs : Function.Involutive σ) (p x f w : V → ℝ)
    (hm : dot (fun i => p (σ i) - w i) (fun i => x i - f i) = 0) :
    dot w (fun i => x i - p i) + pairs σ (fun i => x i - p i)
        - (pairs σ x - pairs σ f) =
      dot w (fun i => f i - p i) + pairs σ (fun i => f i - p i) := by
  have hx := expansion σ hs p (fun i => x i - p i)
  have hf := expansion σ hs p (fun i => f i - p i)
  have he (t : V → ℝ) : (fun i => p i + (t i - p i)) = t := by
    funext i
    ring
  rw [he x] at hx
  rw [he f] at hf
  unfold dot at *
  simp only [sub_mul, mul_sub, sum_sub_distrib] at *
  linarith

private theorem uniformSum (f : V → ℝ) (c : ℝ) (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ Fintype.card V * c := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa using (sum_le_sum (s := univ) fun i _ => h i)

/-- A deterministic error bound for the quadratic approximation. See `lem:remainder`. -/
theorem remainder {V : Type} [Fintype V] (σ : Equiv.Perm V)
    (v w z a u t : V → ℝ) (C D : ℝ) (ho : bracket v w z = 0)
    (hc : ∀ i, |w i * (u i - v i*z i - a i)| ≤ C)
    (hd : ∀ i, |u i * u (σ i) - t i * t (σ i)| ≤ D) :
    |dot w u + pairs σ u - (dot w a + pairs σ t)| ≤
      Fintype.card V * (C + D/2) := by
  have H := uniformSum _ _ hc
  have J := uniformSum _ _ hd
  have eq : ∑ i, w i * (u i - v i * z i - a i) =
      dot w u - bracket v w z - dot w a := by
    unfold dot bracket
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eq, ho] at H
  rw [sum_sub_distrib] at J
  unfold pairs
  rw [abs_le] at H J ⊢
  constructor <;> linarith

/-- The expected quadratic loss in terms of the covariance matrix. See `lem:trace`. -/
theorem trace {V Ω : Type} [Fintype V] [Fintype Ω] (σ : Equiv.Perm V)
    (μ : Ω → ℝ) (X : Ω → V → ℝ) (a v : V → ℝ) (L : V → V → ℝ)
    (hc : ∀ i j, ∑ s, μ s * (X s i * X s j) = L i j) :
    (∑ s, μ s * (dot a (fun i => (X s i)^2) +
      pairs σ (fun i => v i * X s i))) =
      (∑ i, a i * L i i) + (∑ i, v i * v (σ i) * L i (σ i))/2 := by
  unfold dot pairs
  simp only [mul_add, div_eq_mul_inv, ← mul_assoc, mul_sum, sum_add_distrib, ← sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset Ω))]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← hc, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← hc, mul_sum]
    exact sum_congr rfl fun s _ => by ring

/-- Additive orthogonality cancels the constant in the bias formula. See `lem:cancel`. -/
theorem cancellation {V : Type} [Fintype V] (w v p h : V → ℝ)
    (ho : bracket v w h = 0) :
    (∑ i, w i * v i * (1 - 2*p i) * h i)/2 =
      -(∑ i, w i * v i * p i * h i) := by
  unfold bracket at ho
  have he : (∑ i, w i * v i * (1 - 2*p i) * h i) =
      (∑ i, v i*w i*h i) - 2 * ∑ i, w i * v i * p i * h i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he, ho]
  ring

end DyadScore
