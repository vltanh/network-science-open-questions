module

public import CliqueSubdivisions.PivotStep
public import CliqueSubdivisions.ForestFit

/-! The number of candidate steps on a compact positive interval cancels
the scale of the upper bound per step. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest

variable {n R D k : ℕ} {H : SimpleGraph (Fin R)} {a c C : ℝ} {m : Fin (n.choose 2)}

lemma step_pos (hn : 0 < n) (ha : 0 < a) (hm : m ∈ steps n D a c) :
    n < 2*(m.val+1) := by
  have h := (lt_div_iff₀ (width_pos hn D)).mp (ha.trans (mem_filter.mp hm).2.1)
  rw [zero_mul] at h
  exact_mod_cast sub_pos.mp h

lemma span (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) :
    ((steps n D a c).card:ℝ) ≤ c * width n D := by
  let f (i : Fin (n.choose 2)) := 2 * (i.val+1) - n
  have h : (steps n D a c).card ≤ (Icc 1 ⌊c * width n D⌋₊).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hl := step_pos hn ha hi
      apply mem_Icc.mpr
      refine ⟨by unfold f;omega,Nat.le_floor ?_⟩
      unfold f
      rw [Nat.cast_sub hl.le]
      push_cast
      have hh := (div_le_iff₀ (width_pos hn D)).mp (mem_filter.mp hi).2.2
      push_cast at hh
      exact hh
    intro i hi j hj he
    have hl := step_pos hn ha hi
    have hl' := step_pos hn ha hj
    unfold f at he
    apply Fin.ext
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (mul_nonneg hc.le (width_pos hn D).le))

lemma window_charge (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D)
    (hk : 65536*(max D R+1)^4 ≤ k) (hn : 0 < n)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) :
    ∑ m ∈ steps n D a c, prob uniformOrder (failure H D k (C*factorD D n) m) ≤
      2*c*fee H D k C := by
  let L := C*factorD D n
  have hr := factor_pos hn D
  have hn' : 0 < (n:ℝ) := by positivity
  have hl : 0 ≤ L := mul_nonneg hC hr.le
  calc
    _ ≤ ∑ _m ∈ steps n D a c, fee H D k L / ((n:ℝ)/2) := by
      apply sum_le_sum
      intro m hm
      rw [le_div_iff₀ (by positivity),mul_comm]
      have hh : (n:ℝ) / 2 ≤ (m.val:ℝ)+1 := by
        refine (div_le_iff₀ (by norm_num)).mpr ?_
        rw [mul_comm]
        exact_mod_cast (step_pos hn ha hm).le
      exact (mul_le_mul_of_nonneg_right hh (prob_nonneg uniform_nonneg _)).trans
        (failure_bound hH hd hD hk hl m)
    _ ≤ c*width n D * (fee H D k L / ((n:ℝ)/2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (span hn ha hc)
        (div_nonneg (fee_nonneg _ _ _ hl) (by positivity))
    _ = _ := by
      unfold L fee width factorD
      rw [Real.rpow_sub hn',Real.rpow_one]
      unfold factorD at hr
      field_simp

lemma fee_small (H : SimpleGraph (Fin R)) (D : ℕ) (c C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 65536*(max D R+1)^4 ≤ k ∧ 2*c*fee H D k C < ε := by
  have hr : Tendsto (fun k : ℕ => 2*c*fee H D k C) atTop (𝓝 0) := by
    have ht := ((tendsto_natCast_atTop_atTop.const_div_atTop
      (1024*((max D R:ℕ)+1:ℝ)^6)).mul_const ((cap H D:ℝ)*C)).const_mul 16
    unfold fee Arms.risk
    simpa only [mul_zero,zero_mul] using ht.const_mul (2*c)
  exact ((eventually_ge_atTop _).and (hr.eventually_lt_const hε)).exists

end

end CliqueSubdivisions.Pivot
