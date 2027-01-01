module

public import CliqueSubdivisions.PivotMomentEndpoint

@[expose] public section

namespace CliqueSubdivisions.Pivot.Moment

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms

open Simplicity

variable {V : Type} [DecidableEq V] {m : ℕ} {v : Slot m → V}
    {q : Slot m → Slot m} {K : ℕ}

lemma hits_sq (v : Slot m → V) (π : Shuffle m) {U : Finset (Slot m)} (hk : U.card ≤ K) :
    ((hits v π U).card:ℝ)^2 ≤ K * ∑ j ∈ U, count v π j ^ 2 := by
  have ht : ((hits v π U).card:ℝ) = ∑ j ∈ U, count v π j := by
    unfold count hits
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  rw [ht]
  refine le_trans (b := (U.card:ℝ) * ∑ j ∈ U, count v π j ^ 2) ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (count v π)

lemma selected_energy (hq : (group v q).Nonempty) {U : Finset (Slot m)}
    (hU : U ⊆ branches v) (hk : U.card ≤ K) :
    (branches v).card * (∑ j ∈ U, energy v q j) ≤ K * ∑ j ∈ branches v, energy v q j := by
  rw [mul_sum]
  have h (i) (hi : i ∈ U) : (branches v).card * energy v q i ≤
      ∑ j ∈ branches v, energy v q j := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j hj => energy_le hq (hU hi) hj
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (sum_nonneg fun _ _ => energy_nonneg _ _ _)

lemma selected_group (hq : (group v q).Nonempty) {U : Finset (Slot m)}
    (hU : U ⊆ branches v) (hk : U.card ≤ K) :
    (branches v).card * (∑ π ∈ group v q, ((hits v π U).card:ℝ)^2) ≤
      (K:ℝ)^2 * ∑ j ∈ branches v, energy v q j := by
  have hs : (∑ π ∈ group v q, ((hits v π U).card:ℝ)^2) ≤ K * ∑ j ∈ U, energy v q j := by
    refine (sum_le_sum fun π _ => hits_sq v π hk).trans_eq ?_
    unfold energy
    rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (selected_energy hq hU hk) (Nat.cast_nonneg _)

lemma average_group (U : (Slot m → Slot m) → Finset (Slot m))
    (hU : ∀ π : Shuffle m, U (kernel v π) ⊆ branches v)
    (hK : ∀ π : Shuffle m, (U (kernel v π)).card ≤ K) :
    (branches v).card * (∑ π : Shuffle m, ((hits v π (U (kernel v π))).card:ℝ)^2) ≤
      (K:ℝ)^2 * (∑ j ∈ branches v, ∑ π : Shuffle m, count v π j ^ 2) := by
  have he (j) : (∑ π : Shuffle m, count v π j ^ 2) =
      ∑ q, energy v q j := (sum_fiberwise univ (kernel v) (fun π => count v π j ^ 2)).symm
  rw [← sum_fiberwise univ (kernel v),sum_congr rfl (fun j _ => he j),sum_comm (s := branches v),
    mul_sum,mul_sum]
  apply sum_le_sum
  intro q _
  change (branches v).card * (∑ π ∈ group v q, ((hits v π (U (kernel v π))).card:ℝ)^2) ≤ _
  by_cases hg : (group v q).Nonempty
  · obtain ⟨φ,hφ⟩ := hg
    rw [sum_congr rfl (g := fun π => ((hits v π (U q)).card:ℝ)^2)
      (fun π hπ => by rw [group_iff.mp hπ])]
    rw [← group_iff.mp hφ]
    exact selected_group (by exact ⟨φ,group_iff.mpr rfl⟩) (hU φ) (hK φ)
  rw [not_nonempty_iff_eq_empty.mp hg,sum_empty,mul_zero]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => energy_nonneg _ _ _)

end

end CliqueSubdivisions.Pivot.Moment
