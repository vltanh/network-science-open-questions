module

public import CycleTrace.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

set_option maxHeartbeats 2000000 in
private theorem smallRange : ∀ d ∈ List.range 93, 3 ≤ d → ∀ i ∈ List.range (d+1),
    (i+1)^(2*(d+1)) ≤ (2*d-1)^(d+1+i) := by decide +kernel

private theorem middleRange : ∀ d ∈ List.range 145, 93 ≤ d →
    (2*d-1)^(d+1+35) < 36^(2*(d+1)) := by decide +kernel

private theorem auxiliaryGrowth (t : ℕ) (ht : 17 ≤ t) :
    ((t:ℝ)+1)^5 < (5/2:ℝ)^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have ht' : (17:ℝ) ≤ t := by exact_mod_cast ht
    have hstep : ((t+1:ℕ):ℝ)+1 ≤ ((t:ℝ)+1) * (6/5) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    calc
      _ ≤ (((t:ℝ)+1) * (6/5))^5 := pow_le_pow_left₀ (by positivity) hstep _
      _ = ((t:ℝ)+1)^5 * (6/5)^5 := mul_pow _ _ _
      _ < (5/2:ℝ)^(t-1) * (5/2) := by
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ih (by norm_num)
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_succ, show t-1+1 = t+1-1 by omega]

private theorem largeIndex (q d t i : ℕ)
    (ht : 17 ≤ t) (htd : t*t ≤ 2*d) (hqu : q < (t+1)*(t+1)) (hqp : 0 < q)
    (hi : i = 5*(t+1)/2) :
    i+2 ≤ d ∧ q^(d+1+i) < (i+1)^(2*(d+1)) := by
  have hi' : 2*i ≤ 5*(t+1) := by omega
  have hqp' : 0 < (q:ℝ) := by exact_mod_cast hqp
  have hqu' : (q:ℝ) ≤ ((t:ℝ)+1)^2 := by rw [sq]; exact_mod_cast hqu.le
  have ht1 : 1 ≤ (t:ℝ)+1 := by simp
  have hsq : (q:ℝ) * (5/2)^2 ≤ ((i:ℝ)+1)^2 := by
    have hh : 5*((t:ℝ)+1) ≤ 2*((i:ℝ)+1) := by
      exact_mod_cast (show 5*(t+1) ≤ 2*(i+1) by omega)
    have hh' : ((t:ℝ)+1) * (5/2) ≤ (i:ℝ)+1 := by linarith
    exact (mul_le_mul_of_nonneg_right hqu' (by positivity : (0:ℝ) ≤ (5/2)^2)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hh' 2)
  have hexp : (t-1)*(t+1) ≤ 2*(d+1) := by
    have hq : (t-1)*(t+1)+1 = t*t := by
      have hpos : 0 < t*t := by positivity
      rw [Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega
  have hlt : (q:ℝ)^i < ((5/2:ℝ)^2)^(d+1) := calc
    _ ≤ (((t:ℝ)+1)^2)^i := pow_le_pow_left₀ hqp'.le hqu' _
    _ ≤ (((t:ℝ)+1)^5)^(t+1) := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ ht1 hi'
    _ < ((5/2:ℝ)^(t-1))^(t+1) := pow_lt_pow_left₀
      (auxiliaryGrowth t ht) (by positivity) (by omega)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
  have hd : i+2 ≤ d := by nlinarith
  refine ⟨hd, ?_⟩
  have hu : (q:ℝ)^(d+1+i) < ((i:ℝ)+1)^(2*(d+1)) := by
    rw [pow_add, pow_mul]
    exact (mul_lt_mul_of_pos_left hlt (by positivity : 0 < (q:ℝ)^(d+1))).trans_le
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsq _)
  exact_mod_cast hu

/-- Dipoles violate the test at every degree past the cutoff. See `lem:obstruction`. -/
theorem obstruction (d : ℕ) (hd : 93 ≤ d) :
    ∃ i : ℕ, i+2 ≤ d ∧ (2*d-1)^(d+1+i) < (i+1)^(2*(d+1)) := by
  by_cases hm : d < 145
  · exact ⟨35, by omega, middleRange d (List.mem_range.mpr hm) hd⟩
  let q := 2*d-1
  let t := Nat.sqrt q
  have ht : 17 ≤ t := Nat.le_sqrt.mpr (by unfold q; omega)
  have htd := (Nat.sqrt_le q).trans (show q ≤ 2*d by unfold q; omega)
  exact ⟨5*(t+1)/2, largeIndex q d t _ ht htd (Nat.lt_succ_sqrt q)
    (by unfold q; omega) rfl⟩

/-- The numerical test has a sharp threshold for the cycle model. See `thm:threshold`. -/
theorem threshold (d : ℕ) (μ : ℕ → ℝ) (hd : 2 ≤ d)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∀ i, μ i ≤ (i : ℝ)+1)
    (hl : ∀ i, i+2 ≤ d → (i : ℝ)+1 ≤ μ i)
    (h2 : d = 2 → μ 2 ^ 2 ≤ 6) :
    Test (d+1) (2*d-1) μ ↔ d ≤ 92 := by
  constructor
  · intro ht
    by_contra! hd'
    obtain ⟨i,hi,hbad⟩ := obstruction d hd'
    have hle := (pow_le_pow_left₀ (by positivity) (hl i hi) (2*(d+1))).trans
      (ht i (by omega))
    exact hbad.not_ge (by exact_mod_cast hle)
  · intro hsm i hi
    by_cases hx : d = 2 ∧ i = 2
    · obtain ⟨rfl,rfl⟩ := hx
      calc
        _ = (μ 2 ^ 2) ^ 3 := (pow_mul _ 2 3)
        _ ≤ (6:ℝ)^3 := pow_le_pow_left₀ (by positivity) (h2 rfl) 3
        _ ≤ _ := by norm_num
    have hh : (i+1)^(2*(d+1)) ≤ (2*d-1)^(d+1+i) := by
      by_cases hd2 : d = 2
      · subst d
        have hsmall : ∀ j ∈ List.range 2, (j+1)^(2*(2+1)) ≤ (2*2-1)^(2+1+j) := by
          decide
        exact hsmall i (List.mem_range.mpr (by omega))
      exact smallRange d (List.mem_range.mpr (by omega)) (by omega) i (List.mem_range.mpr hi)
    exact (pow_le_pow_left₀ (hn i) (hu i) (2*(d+1))).trans (by exact_mod_cast hh)

end CycleTrace
