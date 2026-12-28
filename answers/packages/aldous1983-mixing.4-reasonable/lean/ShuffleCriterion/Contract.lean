module

public import ShuffleCriterion.Words
public import ShuffleCriterion.Energy

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

namespace ShuffleCriterion

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
lemma order_pos (G : Type) [Fintype G] [Nonempty G] : 0 < (Fintype.card G : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := G))

private def uniform (G : Type) [Fintype G] [Nonempty G] : Law G where
  p := fun _ => (Fintype.card G : ℝ)⁻¹
  pos := by intro; positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (order_pos G).ne']

private lemma average (f : G → ℝ) (hf : ∑ x, f x = 0) : step (uniform G) f = 0 := by
  funext x
  have h : ∑ g, f (x * g⁻¹) = 0 :=
    (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft x)) f).trans hf
  simp [step, uniform, ← mul_sum, h]

private lemma horizontal (P : Law G) (f : G → ℝ) (hf : ∑ x, f x = 0) (T : ℕ) :
    (∑ g, (uniform G).p g * cost (track P f T) g 0) =
      2 * ∑ i, energy (track P f T i) := by
  simp only [cost, Int.cast_zero, add_zero]
  rw [weighted_swap, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hz : ∑ x, track P f T i x = 0 := by
    unfold track
    split
    · simp
    · exact (mass_run P f _).trans hf
  rw [moment, average _ hz]
  simp [two_mul]

private lemma limit_mass (P : Law G) (η : ℝ) (he : 0 < η) (f : G → ℝ) (hf : 0 < energy f)
    (T : ℕ) (hT : 0 < T) :
    Large P η {g | cost (track P f T) g 1 ≤ 4 * energy f / η} := by
  let A := {g | cost (track P f T) g 1 ≤ 4 * energy f / η}
  have h : (∑ g, if g ∈ A then (0 : ℝ) else P.p g) * (4 * energy f / η) ≤ 2 * energy f := by
    rw [sum_mul, ← cylinder P f T hT]
    refine sum_le_sum fun g _ => ?_
    split
    · rw [zero_mul]
      exact mul_nonneg (P.pos g)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    · rename_i h
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (P.pos g)
  change (∑ g, if g ∈ A then (0 : ℝ) else P.p g) < η
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 4 * energy f / η)
  exact h.trans_lt (by rw [mul_div_cancel₀ _ he.ne']; linarith)

private lemma sufficient_cost (P : Law G) (η : ℝ) (L T : ℕ) (he : 0 < η)
    (hT : 0 < T) (hr : Robust P η L) (f : G → ℝ) (hf : 0 < energy f) (g : G) :
    cost (track P f T) g 0 ≤ (L : ℝ) ^ 2 * (4 * energy f / η) := by
  obtain ⟨k, hk, hw⟩ := hr _ (limit_mass P η he f hf T hT) g
  refine le_trans (propagation T _ _ _ (by positivity) (fun _ h => h) _ _ _ hw) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2)
    (by positivity)

private lemma track_lower (P : Law G) (f : G → ℝ) (T : ℕ) :
    T * energy (run P f T) ≤ ∑ i, energy (track P f T i) := by
  rw [Fin.sum_univ_castSucc]
  refine le_trans ?_ (le_add_of_nonneg_right (energy_nonneg _))
  calc
    _ = ∑ _ : Fin T, energy (run P f T) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by rw [track_cast]; exact decay P f i.isLt.le

/-- Balanced expressions force geometric contraction on mean-zero inputs. See `thm:contract`. -/
theorem contraction {G : Type} [Group G] [Fintype G] (P : Law G) (η : ℝ)
    (L T : ℕ) (he : 0 < η) (hT : 0 < T) (ht : 8 * (L : ℝ) ^ 2 ≤ η * T)
    (hr : Robust P η L) (f : G → ℝ) (hf : ∑ x, f x = 0) :
    energy (run P f T) ≤ energy f / 4 := by
  by_cases h : 0 < energy f
  · have ha : 2 * (T : ℝ) * energy (run P f T) ≤
        (L : ℝ) ^ 2 * (4 * energy f / η) := by
      rw [mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left (track_lower P f T) (by norm_num)) ?_
      rw [← horizontal P f hf T]
      calc
        _ ≤ ∑ g, (uniform G).p g * ((L : ℝ) ^ 2 * (4 * energy f / η)) :=
          sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (sufficient_cost P η L T he hT hr f h g) ((uniform G).pos _)
        _ = _ := by rw [← sum_mul, (uniform G).total, one_mul]
    rw [← mul_div_assoc, le_div_iff₀ he] at ha
    have ht' : 0 < (T : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ (mul_pos he ht')
    linarith [mul_le_mul_of_nonneg_right ht h.le]
  · have hz : energy f = 0 := le_antisymm (not_lt.mp h) (energy_nonneg _)
    have hq : energy (run P f T) ≤ energy f := decay P f (Nat.zero_le T)
    linarith

end ShuffleCriterion
