module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Mesh

variable {τ : Measure ℝ} {n i j : ℕ} {t : ℝ}

def point (n i : ℕ) : ℝ := 1 + (i:ℝ)/n

def cell (n i : ℕ) : Set ℝ := Set.Ico (point n i) (point n (i+1))

lemma point_succ (n i : ℕ) : point n (i+1) = point n i + 1/(n:ℝ) := by
  simp [point, add_div, add_assoc]

lemma point_mono (n : ℕ) : Monotone (point n) := by
  intro i j hij
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _))

lemma point_mem (hn : 0 < n) (hi : i ∈ range (n+1)) : point n i ∈ Set.Icc (1:ℝ) 2 := by
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  refine (point_mono n (Nat.le_of_lt_succ (mem_range.mp hi))).trans ?_
  rw [point, div_self (by positivity : (n:ℝ) ≠ 0)]
  norm_num

/-- The cell starting at 2 contains any atom at the right endpoint. -/
lemma cover (hn : 0 < n) (ht : t ∈ Set.Icc (1:ℝ) 2) :
    ∃ i ∈ range (n+1), t ∈ cell n i := by
  let i := ⌊(t-1)*(n:ℝ)⌋₊
  have hp : 0 < (n:ℝ) := by positivity
  have h0 : 0 ≤ (t-1)*(n:ℝ) := mul_nonneg (sub_nonneg.mpr ht.1) hp.le
  have hi : (i:ℝ) ≤ (t-1)*n := Nat.floor_le h0
  have hu : (t-1)*(n:ℝ) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hni : (i:ℝ) ≤ n := hi.trans (mul_le_of_le_one_left hp.le (by linarith [ht.2]))
  have hle : i ≤ n := by exact_mod_cast hni
  refine ⟨i, mem_range.mpr (Nat.lt_succ_of_le hle), ?_, ?_⟩
  · rw [point]
    linarith [(div_le_iff₀ hp).mpr hi]
  · rw [point, Nat.cast_add_one]
    linarith [(lt_div_iff₀ hp).mpr hu]

lemma dist_point (ht : t ∈ cell n i) : dist (point n i) t < 1/(n:ℝ) := by
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1)]
  have hu := ht.2
  rw [point_succ] at hu
  linarith

lemma interval_pair (hl : IntervalLaw τ) (hn : 0 < n) (hij : i < j) :
    τ.real (cell n i) * τ.real (cell n (j+1)) ≤
    τ.real (cell n (i+1)) * τ.real (cell n j) := by
  have hstep : point n i + 1/(n:ℝ) ≤ point n j := by
    rw [← point_succ]
    exact point_mono n hij
  have htwo (u h : ℝ) : u+h+h = u+2*h := by ring
  simp only [cell, point_succ, htwo]
  exact hl (point n i) (point n j) (1/(n:ℝ)) hstep (by positivity)

def weight (τ : Measure ℝ) (x : ℝ) (n i : ℕ) : ℝ :=
  if i < n+1 then τ.real (cell n i) * Real.exp (-x * point n i) else 0

lemma weight_nonneg (τ : Measure ℝ) (x : ℝ) (n i : ℕ) : 0 ≤ weight τ x n i := by
  unfold weight
  split
  · exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  · exact le_rfl

lemma weights (hl : IntervalLaw τ) (x : ℝ) (hn : 0 < n) :
    Weights (n+1) (weight τ x n) := by
  refine ⟨weight_nonneg τ x n, ?_, ?_⟩
  · intro i hi
    exact ite_eq_right (not_lt.mpr hi)
  intro i j hij
  rcases hij.eq_or_lt with h|h
  · subst j
    exact (mul_comm _ _).le
  by_cases hj : j+1 < n+1
  · have h₁ : i < n+1 := by omega
    have h₂ : i+1 < n+1 := by omega
    have h₃ : j < n+1 := by omega
    have he : Real.exp (-x * point n i) * Real.exp (-x * point n (j+1)) =
        Real.exp (-x * point n (i+1)) * Real.exp (-x * point n j) := by
      rw [← Real.exp_add, ← Real.exp_add, point_succ, point_succ]
      congr 1
      ring
    simp only [weight, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃, ite_eq_left hj]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (τ.real (cell n (i+1))), he]
    exact mul_le_mul_of_nonneg_right (interval_pair hl hn h) (by positivity)
  · rw [show weight τ x n (j+1) = 0 from ite_eq_right hj, mul_zero]
    exact mul_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _)

end Mesh

end
end MayerRatios.Concave
