module

public import Entrance.ForwardBase
public import Mathlib.Algebra.Order.Rearrangement

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {n k : ℕ}

lemma sorted_apply (z : Fin n → ℝ) (i : ℕ) : sorted z i = ranked z i := by
  simp only [sorted,lp.coeFn_sum,Finset.sum_apply]
  by_cases h : i < n
  · rw [sum_eq_single_of_mem (⟨i,h⟩ : Fin n) (mem_univ _)]
    · exact lp.single_apply_self _ _ _
    intro j _ hj
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j.val _ (j := i)
      (fun h => hj (Fin.ext h.symm))
  rw [ranked,dite_eq_right h]
  exact sum_eq_zero fun j _ => lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j.val _
    (j := i) (ne_of_gt (j.isLt.trans_le (le_of_not_gt h)))

lemma rank_nonneg (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (i : ℕ) : 0 ≤ ranked z i := by
  unfold ranked
  split
  · exact hz _
  · exact le_rfl

lemma ranked_above (z : Fin n → ℝ) (i : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    r < ranked z i ↔ ∃ e : Fin (i+1) → Fin n, Function.Injective e ∧ ∀ j, r < z (e j) := by
  constructor
  · intro h
    have hi : i < n := by
      by_contra hi
      rw [ranked,dite_eq_right hi] at h
      exact not_lt.mpr hr h
    rw [ranked,dite_eq_left hi] at h
    refine ⟨Tuple.sortDesc z ∘ Fin.castLE hi, (Tuple.sortDesc z).injective.comp
      (Fin.castLE_injective hi),?_⟩
    intro j
    exact h.trans_le (Tuple.antitone_sortDesc z
      (show Fin.castLE hi j ≤ ⟨i,hi⟩ from Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)))
  rintro ⟨e,he,hr'⟩
  let p := (Tuple.sortDesc z).symm ∘ e
  have hp : Function.Injective p := (Tuple.sortDesc z).symm.injective.comp he
  have h : ∃ j, i ≤ (p j).val := by
    by_contra! hf
    have hinj : Function.Injective (fun j => (⟨(p j).val, hf j⟩ : Fin i)) :=
      fun _ _ heq => hp (Fin.ext (congrArg (@Fin.val i) heq))
    have hc := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨j,hj⟩ := h
  have hi := hj.trans_lt (p j).isLt
  rw [ranked,dite_eq_left hi]
  have hle := Tuple.antitone_sortDesc z (show (⟨i,hi⟩ : Fin n) ≤ p j from Fin.le_def.mpr hj)
  simp only [p,Function.comp_apply,Equiv.apply_symm_apply] at hle
  exact (hr' j).trans_le hle

lemma rank_rearrange (x y : Fin n → ℝ) :
    ∑ i, x i * y i ≤ ∑ i ∈ range n, ranked x i * ranked y i := by
  let e := (Tuple.sortDesc x).trans (Tuple.sortDesc y).symm
  have h := ((Tuple.antitone_sortDesc x).monovary
    (Tuple.antitone_sortDesc y)).sum_mul_comp_perm_le_sum_mul (σ := e)
  simp only [e,Equiv.trans_apply,Function.comp_apply,Equiv.apply_symm_apply] at h
  rw [← Equiv.sum_comp (Tuple.sortDesc x) (fun i => x i * y i),
    ← Fin.sum_univ_eq_sum_range (fun i => ranked x i * ranked y i) n]
  simpa only [ranked,dite_eq_left (Fin.isLt _)] using h

lemma rank_square (z : Fin n → ℝ) {m : ℕ} (hn : n ≤ m) :
    ∑ i ∈ range m, (ranked z i)^2 = ∑ i, z i^2 := by
  rw [← sum_subset (range_mono hn) (fun i _ hi => by
    rw [ranked,dite_eq_right (by simpa only [mem_range] using hi)]; norm_num),
    ← Fin.sum_univ_eq_sum_range (fun i => (ranked z i)^2) n]
  simpa only [ranked,dite_eq_left (Fin.isLt _)] using
    (Equiv.sum_comp (Tuple.sortDesc z) (fun i => z i^2))

lemma mass_square (z : MassSpace) (n : ℕ) (h : ∀ i, n ≤ i → z i = 0) :
    ‖z‖^2 = ∑ i ∈ range n, (z i)^2 := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  norm_num [Real.rpow_two,Real.norm_eq_abs,sq_abs] at he
  exact he.trans (tsum_eq_sum fun i hi => by rw [h i (by simpa using hi)]; norm_num)

lemma dist_ranked (x : Fin n → ℝ) (y : Fin k → ℝ) {m : ℕ} (hn : n ≤ m) (hk : k ≤ m) :
    dist (sorted x) (sorted y) ^ 2 =
      (∑ i, x i ^ 2) + (∑ i, y i ^ 2) - 2 * ∑ i ∈ range m, ranked x i * ranked y i := by
  rw [dist_eq_norm,mass_square _ m,← rank_square x hn,← rank_square y hk,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  · refine sum_congr rfl fun i _ => ?_
    rw [lp.coeFn_sub,Pi.sub_apply,sorted_apply,sorted_apply]
    ring
  intro i hi
  rw [lp.coeFn_sub,Pi.sub_apply,sorted_apply,sorted_apply,ranked,
    dite_eq_right (not_lt.mpr (hn.trans hi)),ranked,dite_eq_right (not_lt.mpr (hk.trans hi)),
    sub_self]

lemma sorted_contraction (x y : Fin n → ℝ) :
    dist (sorted x) (sorted y) ^ 2 ≤ ∑ i, (x i-y i)^2 := by
  rw [dist_ranked _ _ le_rfl le_rfl]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (rank_rearrange x y)
    (by norm_num : 0 ≤ (2:ℝ))) _)
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

lemma coordinate_convergence {z : ℕ → MassSpace} {w : MassSpace}
    (h : Tendsto z atTop (𝓝 w)) (i : ℕ) :
    Tendsto (fun n => z n i) atTop (𝓝 (w i)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro n
  rw [dist_eq_norm,dist_eq_norm]
  exact lp.norm_apply_le_norm (by norm_num) (z n - w) i

end Forward

end Entrance
