module

public import TreeCounts.FindStep

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

namespace Step

lemma diag_zero (s : Step p A G) (ha : Feasible p A) (i : V) : G i i = 0 := by
  have h := s.moves i i
  simpa [cutoff,ha.loopless,(centre_feasible p).loopless] using h

lemma feasible (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A) :
    Feasible p (A-G) := by
  refine ⟨ha.symm.sub s.symm,fun i => ?_,fun i j => ?_,fun i => ?_⟩
  · simp [ha.loopless,s.diag_zero ha]
  · rw [Matrix.sub_apply]
    by_cases e : i = j
    · simp [e,ha.loopless,s.diag_zero ha]
    rcases s.moves i j with hz|⟨_,hg,ht⟩|⟨_,hg,_⟩
    · simp [hz,ha.nonneg]
    · linarith [cutoff_floor hp A e,(centre_feasible p).nonneg i j]
    linarith [ha.nonneg i j]
  rw [← ha.rows]
  simp only [degree,Matrix.sub_apply,sum_sub_distrib,s.zero,sub_zero]

lemma whole (s : Step p A G) (hw : Whole A) : Whole (A-G) := by
  intro i j
  obtain ⟨a,ha⟩ := hw i j
  obtain ⟨b,hb⟩ := s.integral i j
  exact ⟨a-b,by simp [ha,hb]⟩

lemma nearer (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A) (i j : V) :
    |deviation p (A-G) i j| ≤ |deviation p A i j| := by
  simp only [deviation,Matrix.of_apply,Matrix.sub_apply,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  by_cases e : i = j
  · simp [e,s.diag_zero ha]
  have h := cutoff_floor hp A e
  rcases s.moves i j with h0|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · simp [h0]
  · rw [abs_of_pos (by linarith),abs_of_pos (by linarith)]
    linarith
  rw [abs_of_neg (by linarith),abs_of_neg (by linarith)]
  linarith

lemma energy_le (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A) :
    energy (deviation p (A-G)) ≤ energy (deviation p A) :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sq_le_sq.mpr (s.nearer hp ha i j)

lemma shorter (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A) (i : V) :
    rowLength (deviation p (A-G)) i ≤ rowLength (deviation p A) i :=
  Real.sqrt_le_sqrt (sum_le_sum fun j _ => sq_le_sq.mpr (s.nearer hp ha i j))

lemma err (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (he : energy (deviation p A) ≤ 1/9) {i j : V} (hij : i ≠ j) :
    |(1-deviation p (A-G))⁻¹ i j - deviation p (A-G) i j| * (p i * p j)
       ≤ cutoff p A i j - 2 := by
  have hh := (s.energy_le hp ha).trans he
  have hi := inverse_entry (dev_symm (s.feasible hp ha)) hh hij
  have hl : ∀ (X : Matrix V V ℝ) (k : V), 0 ≤ rowLength X k :=
    fun _ _ => Real.sqrt_nonneg _
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (s.shorter hp ha i)
    (by norm_num : (0:ℝ) ≤ 3/2)) (s.shorter hp ha j) (hl _ _)
    (mul_nonneg (by norm_num) (hl _ _))
  apply (mul_le_mul_of_nonneg_right (hi.trans hb) (mul_pos (hp i) (hp j)).le).trans
  rw [cutoff,ite_eq_right hij]
  exact le_of_eq (by ring)

lemma trace_sign (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (he : energy (deviation p A) ≤ 1/9) {i j : V} (hg : G i j ≠ 0) :
    0 < (1-deviation p (A-G))⁻¹ i j *
        (deviation p A j i - deviation p (A-G) j i) := by
  have hij : i ≠ j := fun h => hg (by rw [h,s.diag_zero ha])
  have hp' := mul_pos (hp i) (hp j)
  have hm := s.err hp ha he hij
  have hw : deviation p (A-G) i j * (p i * p j) = A i j - G i j - centre p i j := by
    exact div_mul_cancel₀ _ hp'.ne'
  have hi := (mul_le_mul_of_nonneg_right (le_abs_self _) hp'.le).trans hm
  have hj := (mul_le_mul_of_nonneg_right (neg_le_abs _) hp'.le).trans hm
  have h1 : deviation p A j i = deviation p A i j := (dev_symm ha).apply i j
  have h2 : deviation p (A-G) j i = deviation p (A-G) i j :=
    (dev_symm (s.feasible hp ha)).apply i j
  have hd : deviation p A j i - deviation p (A-G) j i = G i j / (p i * p j) := by
    rw [h1,h2]
    simp only [deviation,Matrix.of_apply, Matrix.sub_apply,← sub_div]
    ring
  rw [hd]
  rcases s.moves i j with h0|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · exact (hg h0).elim
  · apply mul_pos _ (div_pos h1 hp')
    rw [← mul_pos_iff_of_pos_right hp']
    linarith only [h2,h3,hw,hj]
  apply mul_pos_of_neg_of_neg _ (div_neg_of_neg_of_pos h2 hp')
  rw [← mul_lt_mul_iff_left₀ hp',zero_mul]
  linarith only [h1,h3,hw,hi]

end Step

end TreeCounts
