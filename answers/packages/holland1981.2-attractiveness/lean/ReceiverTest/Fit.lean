module

public import ReceiverTest.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

private theorem cellFit (y z m : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (pos : 0 < y → 0 < z) (hm : 0 < m) :
    y * Real.log z - m*z ≤ y * Real.log (y/m) - y := by
  rcases hy.eq_or_lt with eq|hy
  · subst y
    simp [mul_nonneg hm.le hz]
  have hp := pos hy
  have hh := Real.log_le_sub_one_of_pos (div_pos hp (div_pos hy hm))
  rw [Real.log_div hp.ne' (div_pos hy hm).ne'] at hh
  have le := mul_le_mul_of_nonneg_left hh hy.le
  have eq : y*(z/(y/m)-1) = m*z-y := by field_simp
  rw [eq] at le
  linarith

private theorem factorFit {V : Type} [Fintype V] (u r : V → ℝ) (m : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hr : available u r) (hm : 0 < m) :
    (∑ i, u i * Real.log (r i)) - (∑ i, r i) * m ≤
      (∑ i, u i * Real.log (u i / m)) - ∑ i, u i := by
  have h := sum_le_sum (s := univ) fun i _ =>
    cellFit (u i) (r i) m (hu i) (hr i).1 (hr i).2 hm
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, mul_comm m] at h
  exact h

/-- Normalized product factors maximize the Poisson criterion at the observed
margins, including zero rows and columns. See `thm:fit`. -/
theorem poissonFit {V : Type} [Fintype V] (u v : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∑ i, u i = ∑ i, v i) (hp : 0 < ∑ i, u i) :
    let n : ℝ := Fintype.card V
    let N := ∑ i, u i
    let R := fun i => u i / n
    let S := fun j => v j / (N/n)
    let O := fun _ : V => (1 : ℝ)
    available u R ∧ available v S ∧ ∑ j, S j = n ∧
    (∀ r, available u r → objective u v r O ≤ objective u v R O) ∧
    (∀ r t, available u r → available v t → (∑ j, t j) = n →
      objective u v r t ≤ objective u v R S) ∧
    2 * (objective u v R S - objective u v R O) = ∑ j, D (N/n) (v j) := by
  intro n N R S O
  have nn : 0 < n := by
    have ne : Nonempty V := by
      by_contra! h
      simp at hp
    unfold n
    positivity
  have pos : 0 < N/n := div_pos hp nn
  have ok (x : V → ℝ) (y : ℝ) (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) :
      available x (fun i => x i/y) :=
    fun i => ⟨div_nonneg (hx i) hy.le, fun h => div_pos h hy⟩
  have sr : (∑ i, R i)*n = N := by
    unfold R N
    simp only [div_eq_mul_inv, ← sum_mul, mul_assoc, inv_mul_cancel₀ nn.ne', mul_one]
  have so : ∑ j, O j = n := by simp [O,n]
  have sv : ∑ i, v i = N := ht.symm
  have ss : ∑ j, S j = n := by
    have nz : N ≠ 0 := hp.ne'
    unfold S
    simp only [div_eq_mul_inv, ← sum_mul, sv]
    field_simp
  refine ⟨ok u n hu nn, ok v (N/n) hv pos, ss, ?_, ?_, ?_⟩
  · intro r hr
    unfold objective
    rw [so,sr]
    have h := factorFit u r n hu hr nn
    unfold R N
    linarith
  · intro r t hr ht st
    have h := factorFit u r n hu hr nn
    have l := factorFit v t (N/n) hv ht pos
    rw [st, sv, mul_div_cancel₀ _ nn.ne'] at l
    unfold objective
    rw [st, ss, sr]
    unfold R S N
    linarith
  · unfold objective
    rw [so, ss]
    simp only [S, O, Real.log_one, mul_zero, sum_const_zero, D, ← mul_sum,
      sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sv]
    change 2 * (_ + _ - _ - (_ + 0 - _)) = 2 * (_ - N + n * (N/n))
    rw [mul_div_cancel₀ _ nn.ne']
    ring

/-- The squared norm of the product fit separates into the marginal second moments. See `lem:product`. -/
theorem productSquares {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    (∑ i, ∑ j, (u i * v j / m)^2) =
      ((∑ i, (u i)^2)/m) * ((∑ j, (v j)^2)/m) := by
  simp only [mul_pow, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  ring

/-- When all column counts are at most two, the centered gain depends only
on the double occurrences and the centering constant. See `lem:collision`. -/
theorem collisionGain {V : Type} [Fintype V] (v : V → ℕ) (μ : ℝ)
    (hn : 0 < Fintype.card V) (hp : 0 < ∑ i, v i) (hs : ∀ j, v j ≤ 2) :
    let n : ℝ := Fintype.card V
    let m := (∑ i, (v i : ℝ)) / n
    (∑ j, D m (v j)) - n * (2 * (μ - m * Real.log m)) =
      4 * Real.log 2 * (#{j | v j = 2} : ℝ) - 2 * n * μ := by
  intro n m
  have nn : n ≠ 0 := by unfold n; positivity
  have hv : 0 < ∑ i, (v i : ℝ) := by exact_mod_cast hp
  have hm : 0 < m := div_pos hv (by unfold n; positivity)
  have mv : n*m = ∑ i, (v i : ℝ) := by unfold m; field_simp
  have term (j : V) : D m (v j) =
      (if v j = 2 then 4*Real.log 2 else 0) -
      2*(v j:ℝ)*Real.log m - 2*(v j:ℝ) + 2*m := by
    have h := hs j
    have : v j = 0 ∨ v j = 1 ∨ v j = 2 := by omega
    rcases this with e|e|e <;> norm_num [D, e, Real.log_div, hm.ne'] <;> ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, ← mv]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold n
  ring

end ReceiverTest
