module

public import BeauchampSwitch.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open SimpleGraph Finset

namespace BeauchampSwitch

/-- Concentrating a fixed positive total increases the reciprocal sum. -/
private theorem pair_base {a b c : ℚ} (hc : 0 < c) (ca : c ≤ a) (cb : c ≤ b) :
    a⁻¹ + b⁻¹ ≤ c⁻¹ + (a+b-c)⁻¹ := by
  have ha := hc.trans_le ca
  have hb := hc.trans_le cb
  have d : 0 < a+b-c := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ a+b by linarith)
    (mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr cb))]

private theorem pair_step {a b c d : ℚ} (hc : 0 < c) (hd : 0 < d)
    (small : min c d ≤ min a b) (sums : c+d ≤ a+b) :
    a⁻¹ + b⁻¹ ≤ c⁻¹ + d⁻¹ ∧ (c+d < a+b → a⁻¹ + b⁻¹ < c⁻¹ + d⁻¹) := by
  by_cases e : c ≤ d
  · rw [min_eq_left e, le_min_iff] at small
    have h := pair_base hc small.1 small.2
    have p : 0 < a+b-c := by linarith
    have l := (inv_le_inv₀ p hd).2 (show d ≤ a+b-c by linarith)
    constructor
    · linarith
    intro s
    have := (inv_lt_inv₀ p hd).2 (show d < a+b-c by linarith)
    linarith
  · rw [min_eq_right (le_of_not_ge e), le_min_iff] at small
    have h := pair_base hd small.1 small.2
    have p : 0 < a+b-d := by linarith
    have l := (inv_le_inv₀ p hc).2 (show c ≤ a+b-d by linarith)
    constructor
    · linarith
    intro s
    have := (inv_lt_inv₀ p hc).2 (show c < a+b-d by linarith)
    linarith

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Pairwise comparison of transmissions under a permutation of the vertices. -/
theorem pairing [Nontrivial V] {H : SimpleGraph V} (hn : H.Connected)
    (p : Equiv.Perm V)
    (small : ∀ v, min (score H v) (score H (p v)) ≤ min (score G v) (score G (p v)))
    (sums : ∀ v, score H v + score H (p v) ≤ score G v + score G (p v))
    (strict : ∃ v, score H v + score H (p v) < score G v + score G (p v)) :
    beta G < beta H := by
  have pos (v : V) : 0 < score H v := by
    obtain ⟨w, ne⟩ := exists_ne v
    exact sum_pos' (fun u _ ↦ Nat.cast_nonneg _) ⟨w, mem_univ _,
      by exact_mod_cast hn.pos_dist_of_ne ne.symm⟩
  have all (v : V) := pair_step (pos v) (pos (p v)) (small v) (sums v)
  obtain ⟨u, hu⟩ := strict
  have result := sum_lt_sum (s := univ) (fun v _ ↦ (all v).1)
    ⟨u, mem_univ _, (all u).2 hu⟩
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun v ↦ (score G v)⁻¹),
    Equiv.sum_comp p (fun v ↦ (score H v)⁻¹)] at result
  unfold beta
  linarith

end BeauchampSwitch
