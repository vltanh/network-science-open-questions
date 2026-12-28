module

public import TraceBases.Roots
public import TraceBases.Continuation
public import TraceBases.Propagation

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceBases

/-- A spectral cascade with nonzero pole limits rules out a finite expansion. See `thm:obstruction`. -/
theorem obstruction (s : ℝ) (g : ℕ → ℕ → ℂ) (B S : ℕ → Set ℝ) (L n : ℕ)
    (hs : 0 < s) (hl : L < n ∨ (n = L ∧ (fresh B S L).Infinite))
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x)
    (hp : Poles s (g n) (fresh B S n)) : ¬ Fits s (g n) := by
  intro hf
  have hfinite := finitePoles s (g n) (fresh B S n) hs hf hp
  rcases hl with h|⟨rfl,h⟩
  · exact cascade B S L n h h₀ hg ha hfinite
  exact h hfinite

/-- Quadratic decay per block offsets dyadic multiplicity. See `lem:blocks`. -/
theorem blocks (C : ℝ) (hc : 0 ≤ C) (J : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (hj : ∀ n, (J n).card ≤ 2^n) (hw : ∀ n, ∀ j ∈ J n, ‖w n j‖ ≤ C * (1/4:ℝ)^n) :
    Summable (fun n => ∑ j ∈ J n, ‖w n j‖) ∧ (∑' n, ∑ j ∈ J n, ‖w n j‖) ≤ 2*C := by
  have hm : ∀ n, (∑ j ∈ J n, ‖w n j‖) ≤ C * (1/2:ℝ)^n := by
    intro n
    have hb : ((J n).card : ℝ) ≤ 2^n := by exact_mod_cast hj n
    calc
      _ ≤ ∑ _j ∈ J n, C * (1/4:ℝ)^n := Finset.sum_le_sum (hw n)
      _ = (J n).card * (C * (1/4:ℝ)^n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2^n * (C * (1/4:ℝ)^n) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by rw [mul_left_comm, ← mul_pow]; norm_num
  have hS := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left C
  have ht := Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _) hm
    hS.summable
  refine ⟨ht, (ht.tsum_le_tsum hm hS.summable).trans ?_⟩
  rw [hS.tsum_eq]
  norm_num
  linarith

end TraceBases
