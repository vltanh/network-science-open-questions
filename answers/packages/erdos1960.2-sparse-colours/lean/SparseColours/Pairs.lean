module

public import SparseColours.Deletion
public import SparseColours.Relations
public import Mathlib.Tactic.FieldSimp

/-! Uniform ordered loopless pairs and sharp normalisation of the two-endpoint bound. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem pair_card (U : Finset V) :
    (U.offDiag.card : ℝ) = (U.card : ℝ) * (U.card - 1) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

theorem pair_sum (f : V × V → ℝ) :
    (∑ e : Pair V, f e.val) = ∑ e ∈ (Finset.univ : Finset V).offDiag, f e :=
  (Finset.sum_subtype _ (fun _ => Iff.rfl) f).symm

theorem pair_flag (U : Finset V) :
    (∑ e : Pair V, if e.val.1 ∈ U ∧ e.val.2 ∈ U then (1 : ℝ) else 0) =
    (U.card : ℝ) * (U.card - 1) := by
  rw [pair_sum (fun e => if e.1 ∈ U ∧ e.2 ∈ U then 1 else 0), Finset.sum_boole]
  have h : (Finset.univ : Finset V).offDiag.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) =
      U.offDiag := by
    ext e
    simp [Finset.mem_offDiag, and_comm, and_left_comm]
  rw [h]
  exact pair_card U

theorem pair_normalise (V : Type*) [Fintype V] :
    (Fintype.card (Pair V) : ℝ) = (Fintype.card V : ℝ) * (Fintype.card V - 1) := by
  rw [Fintype.card_coe, pair_card, Finset.card_univ]

theorem pair_hit_vertex (n : 2 ≤ Fintype.card V) (v : V) :
    avg (hit incident v) = 2 / (Fintype.card V : ℝ) := by
  have h0 : 1 < (Fintype.card V : ℝ) := by exact_mod_cast n
  have h1 : 0 < (Fintype.card V : ℝ) := by linarith
  have h2 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have h (e : Pair V) : hit incident v e =
      1 - if e.val.1 ∈ Finset.univ.erase v ∧ e.val.2 ∈ Finset.univ.erase v
        then 1 else 0 := by
    simp only [hit, incident, decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases a : v = e.val.1 <;> by_cases b : v = e.val.2 <;>
      simp [a, b, Ne.symm, eq_comm]
  unfold avg
  simp only [h, Finset.sum_sub_distrib, pair_flag, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Finset.sum_const, nsmul_eq_mul, mul_one, pair_normalise,
    Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one]
  field_simp
  ring

theorem pair_hit_edge (e : Pair V) :
    avg (fun v => hit incident v e) = 2 / (Fintype.card V : ℝ) := by
  have hne := (Finset.mem_offDiag.mp e.property).2.2
  have h (v : V) : hit incident v e =
      (if v = e.val.1 then 1 else 0) + (if v = e.val.2 then 1 else 0) := by
    simp only [hit, incident, decide_eq_true_eq]
    split_ifs <;> norm_num <;> grind
  simp only [avg, h, Finset.sum_add_distrib]
  simp [inv_mul_eq_div]
  ring

theorem both_endpoints (n : 2 ≤ Fintype.card V) (U : Finset V) :
    avg (fun e : Pair V => if e.val.1 ∈ U ∧ e.val.2 ∈ U then 1 else 0) ≤
      ((U.card : ℝ) / Fintype.card V)^2 := by
  have h0 : 1 < (Fintype.card V : ℝ) := by exact_mod_cast n
  have h1 : 0 < (Fintype.card V : ℝ) := by linarith
  have h2 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have h3 : (U.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast U.card_le_univ
  have h4 : 0 ≤ (U.card : ℝ) := by positivity
  rw [avg, pair_flag, pair_normalise]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h3 h4]

end

end SparseColours
