module

public import CutFactors.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

variable {I J : Type} [Fintype I] [Fintype J]

theorem layer_sum (x N : ℕ) :
    ∑ t ∈ range N, layer x t = min N (x - 1) * x := by
  have e : (range N).filter (fun t => t + 2 ≤ x) = range (min N (x - 1)) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  simp only [layer, ← sum_filter, e, sum_const, card_range, smul_eq_mul]

private theorem mass_sum_le (p : I → ℕ) (N : ℕ) :
    ∑ t ∈ range N, mass p t ≤ pairs p := by
  unfold mass pairs
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [layer_sum, mul_comm]
  exact Nat.mul_le_mul_left _ (min_le_right _ _)

private theorem row_layer (p : I → ℕ) (t : ℕ) :
    mass p t ≤ layer (∑ i, p i) t := by
  unfold mass layer
  split
  · exact sum_le_sum fun i _ => by split <;> omega
  · rename_i h
    apply le_of_eq
    apply sum_eq_zero
    intro i _
    have := single_le_sum (f := p) (fun j _ => Nat.zero_le _) (mem_univ i)
    split <;> omega

/-- Thresholds bound every table and both marginal totals bound the profile. See `thm:profile`. -/
theorem profile_bound {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N) :
    score M ≤ profile N (row M) (col M) ∧
    profile N (row M) (col M) ≤ min (pairs (row M)) (pairs (col M)) := by
  refine ⟨?_, le_min ?_ ?_⟩
  · have e : score M = ∑ t ∈ range N, ∑ i, mass (M i) t := by
      unfold score
      rw [sum_comm (s := range N)]
      refine sum_congr rfl fun i _ => ?_
      unfold pairs mass
      rw [sum_comm (s := range N)]
      refine sum_congr rfl fun j _ => ?_
      have b := (single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (h i)
      rw [layer_sum, min_eq_right (by omega : M i j - 1 ≤ N), mul_comm]
      rfl
    rw [e]
    refine sum_le_sum fun t _ => le_min ?_ ?_
    · exact sum_le_sum fun i _ => row_layer (M i) t
    · unfold mass
      rw [sum_comm]
      exact sum_le_sum fun j _ => row_layer (fun i => M i j) t
  · exact (sum_le_sum fun _ _ => min_le_left _ _).trans (mass_sum_le _ _)
  · exact (sum_le_sum fun _ _ => min_le_right _ _).trans (mass_sum_le _ _)

private theorem mass_pos (p : I → ℕ) (hp : 0 < pairs p) :
    0 < mass p 0 ∧ ∃ i, 2 ≤ p i := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ≤ p i := by
    by_contra! h
    have h0 : pairs p = 0 := sum_eq_zero fun i _ => by
      simp [pair, show p i - 1 = 0 by have := h i; omega]
    omega
  refine ⟨lt_of_lt_of_le ?_ (single_le_sum (f := fun i => layer (p i) 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)), i, hi⟩
  simpa [layer, hi] using (by omega : 0 < p i)

private theorem normalize (T U P Q : ℕ) (h : T ≤ U) (hu : U ≤ min P Q) (h0 : 0 < U) :
    factors T U P Q := by
  have hp : (U : ℝ) ≤ P := by exact_mod_cast hu.trans (min_le_left _ _)
  have hq : (U : ℝ) ≤ Q := by exact_mod_cast hu.trans (min_le_right _ _)
  have ht : (T : ℝ) ≤ U := by exact_mod_cast h
  have hu' : 0 < (U : ℝ) := by exact_mod_cast h0
  have hs : (U : ℝ) ≤ Real.sqrt ((P : ℝ) * Q) := by
    rw [Real.le_sqrt hu'.le (by positivity), sq]
    exact mul_le_mul hp hq hu'.le (hu'.le.trans hp)
  have hd := hu'.trans_le hs
  refine ⟨div_pos hu' hd, (div_le_one hd).2 hs, div_nonneg (by positivity) hu'.le,
    (div_le_one hu').2 ht, ?_⟩
  field_simp

/-- The topology and labeling factors lie in the unit interval and multiply to the score. See `thm:split`. -/
theorem split_score {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N)
    (hp : 0 < pairs (row M)) (hq : 0 < pairs (col M)) :
    factors (score M) (profile N (row M) (col M)) (pairs (row M)) (pairs (col M)) := by
  obtain ⟨hb, hu⟩ := profile_bound M N h
  obtain ⟨hp0, i, hi⟩ := mass_pos _ hp
  have hq0 := (mass_pos _ hq).1
  apply normalize _ _ _ _ hb hu
  exact lt_of_lt_of_le (lt_min hp0 hq0) (single_le_sum
    (f := fun t => min (mass (row M) t) (mass (col M) t))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by have := h i; omega : 0 < N)))

end CutFactors
