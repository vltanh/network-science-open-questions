module

public import MarkedSkeleton.Defs

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace MarkedSkeleton


/-- Cancellation of loop colors. See `lem:loops`. -/
theorem eraseLoops {n : ℕ} {C : Finset (Fin n)} (h : C.Nonempty) :
    ∑ g ∈ C.powerset, (-1 : ℤ)^g.card = 0 := by
  exact sum_powerset_neg_one_pow_card_of_nonempty h

/-- Cancellation of permutations at a repeated pair. See `lem:parallel`. -/
theorem erasePair {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    ∑ p : Equiv.Perm (Fin n), (Equiv.Perm.sign p : ℤ) = 0 := by
  have hs := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))
    (fun p => (Equiv.Perm.sign p : ℤ))
  change ∑ p, (Equiv.Perm.sign (Equiv.swap a b * p) : ℤ) = _ at hs
  simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h, Units.val_neg,
    neg_one_mul, Finset.sum_neg_distrib] at hs
  omega

/-- Cancellation of the fictitious slot and the first list entry. See `lem:restore`. -/
theorem restore {α : Type*} (p : Option α × List α) :
    toggle (toggle p) = p ∧
    (toggle p).1.toList ++ (toggle p).2 = p.1.toList ++ p.2 ∧
    (p ≠ (none, []) → (-1 : ℤ)^(toggle p).2.length = -((-1 : ℤ)^p.2.length)) := by
  rcases p with ⟨_|a, _|⟨b,l⟩⟩ <;> simp [toggle, pow_succ]

open PowerSeries

@[simp] lemma packet_zero : constantCoeff packet = 1 := by
  simp [packet]

lemma packet_log : X * packet = log ℚ := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, packet, coeff_mk, coeff_log]
    simp [pow_succ]

lemma packet_subst : HasSubst (X * packet) := by
  rw [packet_log]
  exact HasSubst.log

@[simp] lemma ghosts_zero : constantCoeff ghosts = 1 := by
  unfold ghosts
  rw [constantCoeff.eq_def, constantCoeff_subst_of_constantCoeff_zero
    (a := X * packet) (by rw [← constantCoeff.eq_def]; simp)]
  simp [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_exp]

/-- The signed inventory on a fixed nonloop support. See `lem:support`. -/
theorem support (n e : ℕ) :
    PowerSeries.subst (PowerSeries.X * packet) (active n e) * ghosts^n = PowerSeries.X^e := by
  let f := substAlgHom (R := ℚ) packet_subst
  have h : f (exp ℚ) = 1 + X := by
    unfold f
    rw [coe_substAlgHom]
    rw [packet_log, subst_exp_log]
  have hhalf : rescale (1/2 : ℚ) (exp ℚ) * rescale (-(1/2 : ℚ)) (exp ℚ) = 1 := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
    simp
  unfold ghosts
  rw [← coe_substAlgHom (R := ℚ) packet_subst]
  rw [active, map_mul, map_pow, map_sub, map_one, h, add_sub_cancel_left, map_pow,
    mul_assoc, ← mul_pow, ← map_mul, hhalf, map_one, one_pow, mul_one]

end MarkedSkeleton
