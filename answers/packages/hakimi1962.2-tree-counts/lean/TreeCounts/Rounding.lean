module

public import TreeCounts.Target

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ}

namespace Pairs

lemma expand_feasible {y : Edge V → ℝ} (h : Calibrated p d) (hy : ∀ e, 0 ≤ y e)
    (hr : ∀ v, ∑ e ∈ (graph V).star v, y e = d v) :
    Feasible p (expand y) := by
  refine ⟨expand_sym y,expand_diag y,fun i j => ?_,fun i => ?_⟩
  · simp only [expand,Matrix.of_apply]
    split
    · exact hy _
    split
    · exact hy _
    exact le_rfl
  rw [h.prescribed, row (expand_sym y) (expand_diag y)]
  simp only [restricted,hr]

lemma expand_energy (h : Calibrated p d) {y : Edge V → ℝ} (ha : Feasible p (expand y)) :
    energy (deviation p (expand y)) =
      2 * (∑ e, (y e - restrict (centre p) e)^2 / restrict (centre p) e) / total p := by
  let C := deviation p (expand y)
  have ht (i : V) : C i i ^ 2 = 0 := by
    simp [C,deviation,ha.loopless,(centre_feasible p).loopless]
  rw [energy,all _ ht, mul_sum,sum_div]
  refine sum_congr rfl fun e _ => ?_
  have hh : C e.1.2 e.1.1 = C e.1.1 e.1.2 := (dev_symm ha).apply _ _
  have hx : expand y e.1.1 e.1.2 = y e := restricted y e
  change C e.1.1 e.1.2 ^2 + C e.1.2 e.1.1 ^2 = _
  rw [hh]
  simp only [C,deviation,Matrix.of_apply,hx,restrict,centre,ite_eq_right (unequal e)]
  have hi := h.pos e.1.1
  have hj := h.pos e.1.2
  have hw := total_pos h.pos e.1.1
  field_simp
  ring

end Pairs

theorem round_centre (h : Calibrated p d) :
    ∃ Y, Feasible p Y ∧ Whole Y ∧ energy (deviation p Y) ≤ 4 * pairs V / total p := by
  obtain ⟨y,hy,hw,hr,hb⟩ := (Pairs.target h).round
  have ha := Pairs.expand_feasible h hy hr
  refine ⟨Pairs.expand y,ha,Pairs.expand_whole hw,?_⟩
  rw [Pairs.expand_energy h ha]
  rw [Pairs.card] at hb
  exact div_le_div_of_nonneg_right (by linarith only [hb])
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem localization {h : V} (hc : Calibrated p d) (ha : Maximizes p h A) (i j : V) :
    |A i j - centre p i j| ≤ 18 * pairs V := by
  obtain ⟨Y,hy,hw,hb⟩ := round_centre hc
  exact localization_of_rounding hc.pos ha hy hw hb i j

end TreeCounts
