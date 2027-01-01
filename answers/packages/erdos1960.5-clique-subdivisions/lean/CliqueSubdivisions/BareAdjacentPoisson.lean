module

public import CliqueSubdivisions.BareMaximum

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Histogram

variable {n d a : ℕ} {z p ε : ℝ}

private lemma adjacent_nonneg (hz : 0 ≤ z) (d : ℕ) : 0 ≤ tail z d :=
  (shifted_atoms z d).nonneg fun _ => atom_nonneg hz _

private lemma adjacent_unit (hz : 0 ≤ z) (d : ℕ) : tail z d ≤ 1 :=
  sub_le_self _ (sum_nonneg fun i _ => atom_nonneg hz i)

/-- Shift the Poisson atoms by one and retain the smallest possible multiplier. -/
private lemma adjacent_shift (hz : 0 ≤ z) (d : ℕ) :
    tail z (d+1) * ((d+1 : ℕ):ℝ) ≤ tail z d * z := by
  refine hasSum_le ?_ ((shifted_atoms z (d+1)).mul_right _) ((shifted_atoms z d).mul_right _)
  intro i
  rw [← Nat.add_assoc,← atom_step]
  apply mul_le_mul_of_nonneg_left _ (atom_nonneg hz _)
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

lemma adjacent_lambda (hz : 0 ≤ z) (n d : ℕ) :
    Λ n z (d+1) ≤ z * (Λ n z d / (d+1:ℕ)) := by
  unfold Λ
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (adjacent_shift hz d) (Nat.cast_nonneg (α:=ℝ) n)]

/-- The lower tail multiplied by the mean is at most the threshold. -/
lemma adjacent_lower {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    (1-tail x a)*x ≤ a := by
  have ht := shifted_atoms x 1
  have hh : (∑ i ∈ range a, poissonAtom x (i+1)) ≤ 1 :=
    ((ht.summable.sum_le_tsum _ (fun _ _ => atom_nonneg hx _)).trans_eq ht.tsum_eq).trans
      (adjacent_unit hx 1)
  rw [tail,sub_sub_cancel]
  change (∑ i ∈ range a, poissonAtom x i) * x ≤ _
  calc
    _ ≤ (∑ i ∈ range a, poissonAtom x (i+1)) * a := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [← atom_step]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hi))
        (atom_nonneg hx _)
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) hh

lemma adjacent_exists (n : ℕ) (hz : 0 < z) (hs : z ≤ 1) :
    ∃ a : ℕ, IsLeast {d : ℕ | 4 ≤ d ∧ Λ n z d / (d+1:ℕ) ≤ (Real.sqrt z)⁻¹} a := by
  have h : ∃ d : ℕ, 4 ≤ d ∧ Λ n z d / (d+1:ℕ) ≤ (Real.sqrt z)⁻¹ := by
    refine ⟨n+4,by omega,?_⟩
    have hh : Λ n z (n+4) ≤ n :=
      mul_le_of_le_one_right (Nat.cast_nonneg n) (adjacent_unit hz.le _)
    refine le_trans ?_ ((one_le_inv₀ (Real.sqrt_pos_of_pos hz)).mpr (Real.sqrt_le_one.mpr hs))
    rw [div_le_iff₀ (by positivity),one_mul]
    exact hh.trans (Nat.cast_le.mpr (by omega))
  exact ⟨_,Nat.isLeast_find h⟩

lemma adjacent_right (hz : 0 < z) (h : Λ n z a / (a+1:ℕ) ≤ (Real.sqrt z)⁻¹) :
    tail (Λ n z (a+1)) (a+2) ≤ Real.sqrt z := by
  have hx : 0 ≤ Λ n z (a+1) := mul_nonneg (Nat.cast_nonneg _) (adjacent_nonneg hz.le _)
  have ht := Real.sqrt_pos_of_pos hz
  calc
    _ ≤ tail (Λ n z (a+1)) (a+2) * ((a+2:ℕ):ℝ) :=
      le_mul_of_one_le_right (adjacent_nonneg hx _) (by exact_mod_cast (show 1 ≤ a+2 by omega))
    _ ≤ tail (Λ n z (a+1)) (a+1) * Λ n z (a+1) := adjacent_shift hx _
    _ ≤ Λ n z (a+1) := mul_le_of_le_one_left hx (adjacent_unit hx _)
    _ ≤ z * (Real.sqrt z)⁻¹ :=
      (adjacent_lambda hz.le n a).trans (mul_le_mul_of_nonneg_left h hz.le)
    _ = _ := by
      rw [← div_eq_mul_inv,div_eq_iff ht.ne',Real.mul_self_sqrt hz.le]

lemma adjacent_left (hz : 0 < z) (ha : 4 < a)
    (h : IsLeast {d : ℕ | 4 ≤ d ∧ Λ n z d / (d+1:ℕ) ≤ (Real.sqrt z)⁻¹} a) :
    1 - tail (Λ n z (a-1)) a ≤ Real.sqrt z := by
  have hm : (Real.sqrt z)⁻¹ < Λ n z (a-1) / (a:ℝ) := by
    apply lt_of_not_ge
    intro he
    have hh : a ≤ a-1 := h.2 ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
    omega
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  have hz' := Real.sqrt_pos_of_pos hz
  rw [lt_div_iff₀ ha',inv_mul_eq_div,div_lt_iff₀ hz'] at hm
  have hx := pos_of_mul_pos_left (ha'.trans hm) hz'.le
  apply le_of_mul_le_mul_right _ hx
  exact (adjacent_lower hx.le _).trans (hm.le.trans_eq (mul_comm _ _))

end

end CliqueSubdivisions.Bare
