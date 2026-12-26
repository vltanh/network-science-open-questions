module

public import CliqueScores.Spectral
import Mathlib.Tactic.Linarith

public section

open Matrix

namespace CliqueScores

variable {V : Type*} [DecidableEq V] {S A : Matrix V V ℝ} {C : Finset V}

private noncomputable def missing (S : Matrix V V ℝ) (i j : V) : ℝ :=
  1 - (if i = j then 1 else 0) - S i j

private lemma missing_nonneg (hS : Mutual S) (i j : V) : 0 ≤ missing S i j := by
  by_cases he : i = j
  · simp [missing, he, hS.2.1]
  rcases hS.2.2 i j with e|e <;> simp [missing, he, e]

private lemma total_missing (S : Matrix V V ℝ) (C : Finset V) :
    ∑ i ∈ C, ∑ j ∈ C, missing S i j = capacity C - score S C := by
  simp [missing, Finset.sum_sub_distrib, capacity, score]
  ring

/-- A complete block attains capacity, and a missing pair costs at least two. -/
theorem score_gap (hS : Mutual S) (C : Finset V) :
    (Complete S C → score S C = capacity C) ∧
    (¬ Complete S C → score S C ≤ capacity C - 2) := by
  have e := total_missing S C
  constructor
  · intro hc
    have hz : ∑ i ∈ C, ∑ j ∈ C, missing S i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      by_cases he : i = j
      · simp [missing, he, hS.2.1]
      simp [missing, he, hc i hi j hj he]
    exact (sub_eq_zero.mp (e.symm.trans hz)).symm
  · intro hc
    unfold Complete at hc
    push Not at hc
    obtain ⟨i, hi, j, hj, hij, h0⟩ := hc
    have hz := (hS.2.2 i j).resolve_right h0
    have ht : S j i = S i j := congrArg (fun M => M i j) hS.1
    have hr (a b : V) (hb : b ∈ C) (hne : a ≠ b) (h : S a b = 0) :
        1 ≤ ∑ k ∈ C, missing S a k := by
      have hm := Finset.single_le_sum (s := C) (fun k _ => missing_nonneg hS a k) hb
      simpa [missing, hne, h] using hm
    have hsub : ({i, j} : Finset V) ⊆ C := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ =>
      Finset.sum_nonneg (s := C) (fun k _ => missing_nonneg hS a k))
    rw [Finset.sum_pair hij, e] at hb
    linarith [hr i j hj hij hz, hr j i hi (Ne.symm hij) (ht.trans hz)]

lemma pass_iff (hS : Mutual S) (ha : |score A C - score S C| < 1) :
    Pass A C ↔ Complete S C := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ha
  unfold Pass
  constructor
  · intro h
    by_contra hc
    linarith [(score_gap hS C).2 hc]
  · intro hc
    linarith [(score_gap hS C).1 hc]

/-- Testing every one-label extension is equivalent to inclusion maximality. -/
theorem selector (hS : Mutual S) (ha : ∀ D, |score A D - score S D| < 1)
    (C : Finset V) : Selects A C ↔ Clique S C := by
  constructor
  · rintro ⟨hs, hc, hm⟩
    refine ⟨hs, (pass_iff hS (ha C)).mp hc, fun D hD hd => Finset.Subset.antisymm ?_ hD⟩
    intro i hi
    by_contra he
    apply hm i he
    apply (pass_iff hS (ha _)).mpr
    have ht : insert i C ⊆ D := Finset.insert_subset hi hD
    exact fun j hj k hk => hd j (ht hj) k (ht hk)
  · rintro ⟨hs, hc, hm⟩
    refine ⟨hs, (pass_iff hS (ha C)).mpr hc, fun i hi h => hi ?_⟩
    have he := hm _ (Finset.subset_insert i C) ((pass_iff hS (ha _)).mp h)
    rw [← he]
    exact Finset.mem_insert_self _ _

variable [Fintype V]

noncomputable def indicator (C : Finset V) (i : V) : ℝ :=
  if i ∈ C then 1 else 0

lemma indicator_score (A : Matrix V V ℝ) (C : Finset V) :
    indicator C ⬝ᵥ A *ᵥ indicator C = score A C := by
  simp [dotProduct, Matrix.mulVec, score, indicator, ite_mul, mul_ite]

lemma indicator_norm (C : Finset V) :
    indicator C ⬝ᵥ indicator C = (C.card : ℝ) := by
  simp [dotProduct, indicator]

private lemma unit_power (B : Matrix V V ℝ) (R : ℝ) (k : ℕ) : run id B 0 R k = (B, 1) := by
  induction k with
  | zero => simp [run]
  | succ k ih => simp [run, gain, ih]

/-- The same polynomial gives absolute score error at most one half for every subset. -/
theorem score_accuracy (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    |score (filterMatrix (S ^ (d + 1)) d) C - score S C| ≤ 1 / 2 := by
  by_cases hd : d = 0
  · simp [hd, filterMatrix, estimate, unit_power]
  cases isEmpty_or_nonempty V with
  | inl hi => simp [score, Subsingleton.elim C ∅]
  | inr hi =>
    have hq := Fintype.card_pos (α := V)
    have hqr : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hq
    have hr : ∀ i, ∑ j, |S i j| ≤ (Fintype.card V : ℝ) := by
      intro i
      calc
        _ ≤ ∑ _j : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rcases hS.2.2 i j with h|h <;> simp [h]
        _ = _ := by simp
    have hu := quadratic_error hd he hS.1 hqr hr (by positivity)
      (budget hq.ne' d) (indicator C)
    rw [indicator_score, indicator_score, indicator_norm] at hu
    have hl : (C.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ C
    apply hu.trans
    calc
      _ ≤ (Fintype.card V : ℝ) * (2 * (Fintype.card V : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by field_simp

/-- A direct maximal-clique test from any odd walk-count matrix. -/
theorem from_power (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    Selects (filterMatrix (S ^ (d + 1)) d) C ↔ Clique S C :=
  selector hS (fun D => lt_of_le_of_lt (score_accuracy hS he D) (by norm_num)) C

theorem from_cube (hS : Mutual S) (C : Finset V) :
    Selects (filterMatrix (S ^ 3) 2) C ↔ Clique S C :=
  from_power hS (show Even 2 from ⟨1, rfl⟩) C

end CliqueScores
