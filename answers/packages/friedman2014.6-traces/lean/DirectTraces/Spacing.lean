module

public import DirectTraces.Weights

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

private theorem correction (d b i : ℕ) (hi : i ∈ nodes d) :
    ideal d i + 4*((d:ℝ)-i) + b ≤ (sample d b i:ℝ) ∧
    (sample d b i:ℝ) < ideal d i + 4*((d:ℝ)-i) + b + 2 := by
  unfold sample
  push_cast [Nat.cast_sub (nodeBounds hi).2]
  constructor
  · linarith [Nat.le_ceil (ideal d i / 2)]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ ideal d i / 2 by unfold ideal; positivity)]

private theorem idealPos {d i : ℕ} (hi : i ∈ nodes d) : 0 < ideal d i := by
  have hi' := positiveNode hi
  have hd := positiveSize hi
  unfold ideal
  positivity

/-- Parity samples with enlarged denominator gaps. See `lem:spacing`. -/
theorem spacing (d b : ℕ) (hb : b ≤ 1) :
    (∀ i ∈ nodes d, 32*d ≤ sample d b i ∧ sample d b i % 2 = b ∧
      ideal d i ≤ sample d b i ∧ (sample d b i:ℝ) ≤ ideal d i + 8*d) ∧
    ∀ i ∈ nodes d, ∀ j ∈ nodes d, i < j →
      0 < ideal d i - ideal d j ∧
      ideal d i - ideal d j ≤ (sample d b i:ℝ) - sample d b j := by
  constructor
  · intro i hi
    have hi' := positiveNode hi
    have hid : (i:ℝ) ≤ d := by exact_mod_cast (nodeBounds hi).2
    have hd : (1:ℝ) ≤ d := by exact_mod_cast (nodeBounds hi).1.trans_le (nodeBounds hi).2
    have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
    obtain ⟨h₁, h₂⟩ := correction d b i hi
    have h : ideal d i ≤ (sample d b i:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) b)]
    refine ⟨?_, ?_, h, by linarith⟩
    · suffices 32*(d:ℝ) ≤ (sample d b i:ℝ) by exact_mod_cast this
      apply le_trans _ h
      unfold ideal
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ 32*(d:ℝ)*d^2 := by gcongr
        _ = _ := by ring
    · unfold sample
      omega
  intro i hi j hj hij
  have hi' := positiveNode hi
  have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hd := positiveSize hi
  constructor
  · apply sub_pos.mpr
    unfold ideal
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith
  · linarith [(correction d b i hi).1, (correction d b j hj).2]

private theorem gap {d b i j : ℕ} (hb : b ≤ 1) (hi : i ∈ nodes d) (hj : j ∈ nodes d)
    (hne : i ≠ j) :
    0 < |ideal d i - ideal d j| ∧
    |ideal d i - ideal d j| ≤ |(sample d b i:ℝ) - sample d b j| := by
  have aux {u v : ℕ} (hu : u ∈ nodes d) (hv : v ∈ nodes d) (huv : u < v) :
      0 < |ideal d u - ideal d v| ∧
      |ideal d u - ideal d v| ≤ |(sample d b u:ℝ) - sample d b v| := by
    obtain ⟨h₁,h₂⟩ := (spacing d b hb).2 u hu v hv huv
    rw [abs_of_pos h₁, abs_of_pos (h₁.trans_le h₂)]
    exact ⟨h₁,h₂⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux hi hj h
  · rw [abs_sub_comm, abs_sub_comm (sample d b i:ℝ)]
    exact aux hj hi h

/-- Uniform bound on the rounded weights. See `lem:round`. -/
theorem rounded (d b i : ℕ) (hb : b ≤ 1) (hi : i ∈ nodes d) :
    weight d (fun j => (sample d b j:ℝ)) i ≤ 2 := by
  have hi' := positiveNode hi
  have hd := positiveSize hi
  let t : ℝ := (i:ℝ)^2/(4*(d:ℝ)^2)
  have ht : 0 ≤ t := by unfold t; positivity
  have hsi : (sample d b i:ℝ) ≤ ideal d i * Real.exp t := by
    calc
      _ ≤ ideal d i + 8*d := ((spacing d b hb).1 i hi).2.2.2
      _ = ideal d i * (t + 1) := by
        unfold ideal t
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (idealPos hi).le
  have hc : ((nodes d).erase i).card ≤ d := by
    exact card_erase_le.trans_eq (nodesCard d)
  calc
    _ ≤ ∏ j ∈ (nodes d).erase i, (ideal d i / |ideal d i - ideal d j| * Real.exp t) := by
      unfold weight
      apply prod_le_prod₀
      · intro j hj
        positivity
      intro j hj
      obtain ⟨hn,hj'⟩ := mem_erase.mp hj
      obtain ⟨hpos,hgap⟩ := gap hb hi hj' hn.symm
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg (idealPos hi).le (Real.exp_pos _).le) hsi hpos hgap
    _ = weight d (ideal d) i * Real.exp ((((nodes d).erase i).card:ℝ) * t) := by
      rw [prod_mul_distrib, prod_const, Real.exp_natCast_mul, weight]
    _ ≤ (2 * Real.exp (-((i:ℝ)^2)/(2*d))) * Real.exp ((d:ℝ)*t) := by
      exact mul_le_mul (attenuation d i hi) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht)) (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      suffices Real.exp (-((i:ℝ)^2)/(2*d)+(d:ℝ)*t) ≤ 1 by linarith
      apply Real.exp_le_one_iff.mpr
      unfold t
      field_simp
      nlinarith

private theorem reciprocalSquares (d : ℕ) :
    ∑ i ∈ nodes d, 1 / (i:ℝ)^2 ≤ 2 - 2 / ((d:ℝ)+1) := by
  induction d with
  | zero => norm_num [nodes]
  | succ d ih =>
    unfold nodes at *
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith

/-- Total size of the parity samples. See `lem:total`. -/
theorem total (d b : ℕ) (hb : b ≤ 1) :
    (∑ i ∈ nodes d, (sample d b i:ℝ)) ≤ 72*(d:ℝ)^3 := by
  calc
    _ ≤ ∑ i ∈ nodes d, (ideal d i + 8*d) := by
      exact sum_le_sum fun i hi => ((spacing d b hb).1 i hi).2.2.2
    _ = 32*(d:ℝ)^3 * (∑ i ∈ nodes d, 1/(i:ℝ)^2) + d*(8*(d:ℝ)) := by
      simp [sum_add_distrib, ideal, mul_sum, div_eq_mul_inv, nodesCard]
    _ ≤ 32*(d:ℝ)^3 * 2 + d*(8*(d:ℝ)) := by
      have h : (∑ i ∈ nodes d, 1/(i:ℝ)^2) ≤ 2 :=
        (reciprocalSquares d).trans (sub_le_self _ (by positivity))
      gcongr
    _ ≤ _ := by
      by_cases hd : d = 0
      · simp [hd]
      have h : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (d:ℝ))]

/-- Parity samples satisfy the interpolation hypotheses. See `prop:grid`. -/
theorem grid (d b : ℕ) (hb : b ≤ 1) :
    Grid d (fun i => (sample d b i:ℝ)) := by
  refine ⟨fun i hi => (idealPos hi).trans_le ((spacing d b hb).1 i hi).2.2.1,
    ?_, total d b hb, fun i hi => rounded d b i hb hi⟩
  intro i hi j hj heq
  by_contra hn
  obtain ⟨ha,hc⟩ := gap hb hi hj hn
  change (sample d b i:ℝ) = (sample d b j:ℝ) at heq
  rw [heq, sub_self, abs_zero] at hc
  exact ha.not_ge hc

end DirectTraces
