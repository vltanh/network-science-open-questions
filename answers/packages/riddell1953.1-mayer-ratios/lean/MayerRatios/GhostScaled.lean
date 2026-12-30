module

public import MayerRatios.GhostDelete
public import MayerRatios.GhostSparse

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {r : ℝ}

lemma kept (hf : Repulsive f) (n j : ℕ) :
    (∑ T : Tree (Fin (j+n)), face T f n) =
      ((j+n).choose n : ℝ) * ((n:ℝ)+1)^j * (n.factorial * rooted f n) := by
  have hn : n ≤ Fintype.card (Fin (j+n)) := by simp
  have h := deletion hf n hn (fun _ => 1) (fun _ _ _ => le_rfl)
  have h' := deletion hf n hn (fun _ => -1) (fun _ _ _ => le_rfl)
  simp only [one_mul,neg_one_mul,sum_neg_distrib,mul_neg,neg_le_neg_iff,Tree.sum_integral hf,
    Fintype.card_fin,Nat.add_sub_cancel] at h h'
  exact le_antisymm h h'

lemma few_kept (hd : 0 < d) (hf : Repulsive f) {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    (∑ T : Tree (Fin (j+n)), few n #T.leaves * face T f n) ≤
      Real.exp (-(n:ℝ)/100) * ∑ T : Tree (Fin (j+n)), face T f n := by
  have h := deletion hf n (by simp : n ≤ Fintype.card (Fin (j+n))) _ (few_anti n)
  rw [Fintype.card_fin,Nat.add_sub_cancel] at h
  rw [kept hf,mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (few_bound hd hf hn) (by positivity))

lemma cap (hd : 0 < d) (hf : Repulsive f) (n : ℕ) :
    0 ≤ (growth f)⁻¹ ^ n * rooted f n ∧ (growth f)⁻¹ ^ n * rooted f n ≤ 1 := by
  obtain ⟨hl,hu⟩ := (growthBounds hd hf).2.2.1 n
  have hg : 0 < growth f := Real.exp_pos _
  rw [inv_pow]
  exact ⟨mul_nonneg (by positivity) (zero_le_one.trans hl),
    (inv_mul_le_iff₀ (pow_pos hg n)).mpr (by rwa [mul_one])⟩

namespace Family
variable (F : Family f)

lemma vanish {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι < n) (T : Tree ι) :
    face T f n = 0 := by
  have he : occupied T n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro S h
    have hc := (mem_powersetCard.mp (mem_filter.mp h).1).2
    have hN := card_le_univ S
    rw [hc] at hN
    exact hn.not_ge hN
  simp only [face,he,sum_empty]

lemma shifted (hf : Repulsive f) (r : ℝ) (n j : ℕ) :
    row (activity r) (F.coeff (activity r) (j+n)) n = prob n j * (r^n * rooted f n) := by
  rw [F.total,kept hf]
  linear_combination rooted f n * factorial_cancel r n j

lemma exact_sum (hf : Repulsive f) (r : ℝ) (n : ℕ) :
    HasSum (fun N => row (activity r) (F.coeff (activity r) N) n) (r^n * rooted f n) := by
  rw [←hasSum_nat_add_iff' n]
  have hz (N) (hN : N ∈ range n) :
      row (activity r) (F.coeff (activity r) N) n = 0 := by
    rw [F.total,sum_eq_zero (fun T _ => vanish (by simpa only [Fintype.card_fin] using mem_range.mp hN) T),mul_zero]
  rw [sum_eq_zero hz,sub_zero]
  have h := (prob_sum n).mul_right (r^n * rooted f n)
  rw [one_mul] at h
  exact h.congr_fun fun j => F.shifted hf r n j

end Family

end
end MayerRatios.Ghost
