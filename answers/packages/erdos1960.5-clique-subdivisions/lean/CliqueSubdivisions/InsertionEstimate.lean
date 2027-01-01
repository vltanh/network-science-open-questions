module

public import CliqueSubdivisions.InsertionLoss

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Insertion

variable {n D L : ℕ} {p q : ℝ} {V U W B : Finset (Fin n)} {C : Fin n → Fin n → Prop}

lemma loss_nonneg (h : Rates p q) (n D W B L : ℕ) : 0 ≤ loss n D W B L p q := by
  have hp := h.lo
  have hq := sub_nonneg.mpr h.order
  unfold loss
  positivity

lemma insertion_upper (D : ℕ) (h : Rates p q) (hv : V ⊆ U) (hu : U ⊆ W)
    (B : Finset (Fin n)) (C : Fin n → Fin n → Prop) :
    prob (incidentWeight p q) (insertOK D V U W B C) ≤ (seeds D V U).card * p^D := by
  rw [split_prob D hv hu]
  refine (sum_le_sum (g := fun _ => p^D) ?_).trans_eq ?_
  · intro T ht
    have hsub (A : Finset (Fin n)) (ha : A ∩ W = T ∧ clean B C A) : T ⊆ A :=
      ha.1 ▸ inter_subset_left
    exact (prob_mono h.nonneg hsub).trans ((h.forced_le T).trans_eq (by rw [(mem_seed.mp ht).2.1]))
  rw [sum_const, nsmul_eq_mul]

lemma insertion_finite (D : ℕ) (h : Rates p q) (hv : V ⊆ U) (hu : U ⊆ W)
    (B : Finset (Fin n)) (hsym : ∀ x y, C x y → C y x)
    (hcap : ∀ x, (univ.filter (C x)).card ≤ L) :
    (seeds D V U).card * p^D * (1 - loss n D W.card B.card L p q) -
        (U.card:ℝ)^(D-1) * (B.card + (D:ℝ) * L) * p^D ≤
      prob (incidentWeight p q) (insertOK D V U W B C) := by
  let w := incidentWeight (n := n) p q
  let S := seeds D V U
  let ℓ := loss n D W.card B.card L p q
  have h₀ : 0 ≤ p^D := pow_nonneg h.lo _
  have he : ∑ _T ∈ S, p^D * (1-ℓ) ≤ ∑ T ∈ S,
      (prob w (fun A => A ∩ W = T ∧ clean B C A) + if ¬ clean B C T then p^D else 0) := by
    apply sum_le_sum
    intro T ht
    obtain ⟨hs,hd,_⟩ := mem_seed.mp ht
    by_cases hc : clean B C T
    · rw [ite_eq_right (not_not.mpr hc), add_zero]
      have hb := clean_lower h (hs.trans hu) hc hsym hcap
      rw [hd] at hb
      exact hb
    rw [ite_eq_left hc]
    refine (mul_le_of_le_one_right h₀ (sub_le_self _ (loss_nonneg h _ _ _ _ _))).trans ?_
    exact le_add_of_nonneg_left (prob_nonneg h.nonneg _)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, sum_add_distrib,
    ← sum_filter, sum_const, nsmul_eq_mul] at he
  have hf : ((S.filter (fun T => ¬ clean B C T)).card:ℝ) ≤
      (U.card:ℝ)^(D-1) * (B.card + (D:ℝ) * L) := by
    exact_mod_cast faulty_count D V U B hcap
  rw [split_prob D hv hu, sub_le_iff_le_add]
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_right hf h₀) _)

end Insertion

end CliqueSubdivisions
