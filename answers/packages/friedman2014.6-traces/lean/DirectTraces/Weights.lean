module

public import DirectTraces.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

theorem nodesCard (d : ℕ) : (nodes d).card = d := by simp [nodes]

theorem nodeBounds {d i : ℕ} (hi : i ∈ nodes d) : 0 < i ∧ i ≤ d :=
  mem_Icc.mp hi

theorem positiveNode {d i : ℕ} (hi : i ∈ nodes d) : 0 < (i:ℝ) := by
  exact_mod_cast (nodeBounds hi).1

theorem positiveSize {d i : ℕ} (hi : i ∈ nodes d) : 0 < (d:ℝ) :=
  (positiveNode hi).trans_le (by exact_mod_cast (nodeBounds hi).2)

private theorem shifted (d c : ℕ) :
    (∏ j ∈ nodes d, ((c:ℝ)+j)) = ((c+d).factorial:ℝ) / c.factorial := by
  have hc : 0 < (c.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos c
  induction d with
  | zero => simp [nodes, hc.ne']
  | succ d ih =>
    unfold nodes at *
    rw [prod_Icc_succ_top (by omega), ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private theorem nodeProd (d : ℕ) :
    (∏ j ∈ nodes d, (j:ℝ)) = (d.factorial:ℝ) := by
  simpa using shifted d 0

private theorem differences (d i : ℕ) (hi : i ∈ nodes d) :
    (∏ j ∈ (nodes d).erase i, |(j:ℝ)-i|) =
      ((i-1).factorial:ℝ) * (d-i).factorial := by
  obtain ⟨hi₁, hi₂⟩ := nodeBounds hi
  have split : (nodes d).erase i = nodes (i-1) ∪ Icc (i+1) d := by
    ext j
    simp [nodes]
    omega
  have sep : Disjoint (nodes (i-1)) (Icc (i+1) d) := by
    apply disjoint_left.mpr
    simp [nodes]
    omega
  rw [split, prod_union sep, ← nodeProd, ← nodeProd]
  congr 1
  · refine prod_bij' (fun j _ => i-j) (fun j _ => i-j) ?_ ?_ ?_ ?_ ?_
    · simp [nodes]
      omega
    · simp [nodes]
      omega
    · simp [nodes]
      omega
    · simp [nodes]
      omega
    · intro j hj
      have h : j ≤ i := (nodeBounds hj).2.trans (Nat.sub_le _ _)
      rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
      ring
  · refine prod_bij' (fun j _ => j-i) (fun j _ => j+i) ?_ ?_ ?_ ?_ ?_
    · simp [nodes]
      omega
    · simp [nodes]
      omega
    · simp
      omega
    · simp
    · intro j hj
      have h : i ≤ j := le_trans (by omega) (mem_Icc.mp hj).1
      rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private theorem ratio (d i j : ℕ) (hi : i ∈ nodes d) (hj : j ∈ nodes d) :
    ideal d i / |ideal d i - ideal d j| =
      (j:ℝ)^2 / (|(j:ℝ)-i| * (i+j:ℝ)) := by
  have hi' := positiveNode hi
  have hj' := positiveNode hj
  have hd := positiveSize hi
  have hdiff : ideal d i - ideal d j =
      32*(d:ℝ)^3 * ((j:ℝ)-i) * (i+j:ℝ) / ((i:ℝ)^2 * (j:ℝ)^2) := by
    unfold ideal
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 32*(d:ℝ)^3),
    abs_of_pos (by positivity : 0 < (i+j:ℝ)),
    abs_of_pos (by positivity : 0 < (i:ℝ)^2 * (j:ℝ)^2)]
  unfold ideal
  field_simp

/-- Evaluate the unrounded Lagrange weights. See `lem:ideal`. -/
theorem idealWeight (d i : ℕ) (hi : i ∈ nodes d) :
    weight d (ideal d) i =
      2 * ∏ j ∈ nodes i, ((d:ℝ)-i+j) / (d+j:ℝ) := by
  have hi' := positiveNode hi
  have hid := (nodeBounds hi).2
  have hprod : (∏ j ∈ (nodes d).erase i, (j:ℝ)) = (d.factorial:ℝ) / i := by
    rw [eq_div_iff hi'.ne', prod_erase_mul _ _ hi, nodeProd]
  have hplus : (∏ j ∈ (nodes d).erase i, (i+j:ℝ)) =
      ((i+d).factorial:ℝ) / i.factorial / (i+i:ℝ) := by
    rw [eq_div_iff (by positivity), prod_erase_mul _ _ hi, shifted]
  have hshift : (∏ j ∈ nodes i, ((d:ℝ)-i+j)) =
      (d.factorial:ℝ) / (d-i).factorial := by
    rw [← Nat.cast_sub hid, shifted, Nat.sub_add_cancel hid]
  have hi₁ := (nodeBounds hi).1
  have fact : i.factorial = i * (i-1).factorial := by
    simpa [Nat.sub_add_cancel hi₁] using Nat.factorial_succ (i-1)
  have hf : ∀ a : ℕ, 0 < (a.factorial:ℝ) := by
    intro a
    exact_mod_cast Nat.factorial_pos a
  unfold weight
  rw [prod_congr rfl (fun j hj => ratio d i j hi (mem_erase.mp hj).2),
    prod_div_distrib, prod_pow, prod_mul_distrib, differences d i hi, hprod, hplus,
    prod_div_distrib, hshift, shifted, Nat.add_comm d i, fact]
  push_cast
  have h₁ := hf (i-1)
  have h₂ := hf (d-i)
  have h₃ := hf (i+d)
  have h₄ := hf d
  field_simp
  ring

/-- Exponential attenuation of the ideal weights. See `lem:atten`. -/
theorem attenuation (d i : ℕ) (hi : i ∈ nodes d) :
    weight d (ideal d) i ≤ 2 * Real.exp (-((i:ℝ)^2)/(2*d)) := by
  have hd := positiveSize hi
  have hid : (i:ℝ) ≤ d := by exact_mod_cast (nodeBounds hi).2
  rw [idealWeight d i hi]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∏ _ ∈ nodes i, Real.exp (-(i:ℝ)/(2*d)) := by
      apply prod_le_prod₀
      · intro j _
        exact div_nonneg (add_nonneg (sub_nonneg.mpr hid) (by positivity)) (by positivity)
      intro j hj
      have hjd : (j:ℝ) ≤ d := by exact_mod_cast ((nodeBounds hj).2.trans (nodeBounds hi).2)
      apply le_trans _ (Real.add_one_le_exp _)
      field_simp
      nlinarith
    _ = _ := by
      rw [prod_const, nodesCard, ← Real.exp_natCast_mul]
      congr 1
      ring

end DirectTraces
