module

public import ShuffleCriterion.Contract

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

namespace ShuffleCriterion

variable {G : Type} [Group G] [Fintype G]

private def initial (G : Type) [Group G] [Fintype G] (x : G) : ℝ :=
  (if x = 1 then 1 else 0) - (Fintype.card G : ℝ)⁻¹

private lemma centered (G : Type) [Group G] [Fintype G] :
    ∑ x, initial G x = 0 := by
  simp [initial, sum_sub_distrib, (order_pos G).ne']

private lemma initial_energy (G : Type) [Group G] [Fintype G] : energy (initial G) ≤ 1 := by
  let m := (Fintype.card G : ℝ)
  have hm : 0 < m := order_pos G
  have he : energy (initial G) = 1 - m⁻¹ := by
    change (∑ x : G, ((if x = 1 then (1 : ℝ) else 0) - m⁻¹) ^ 2) = _
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ite_pow,
      one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const, card_univ, nsmul_eq_mul,
      Fintype.sum_ite_eq']
    change 1 - 2 * 1 * m⁻¹ + m * (m⁻¹) ^ 2 = _
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (by positivity)

private lemma run_initial (P : Law G) (t : ℕ) (x : G) :
    run P (initial G) t x = walk P t x - (Fintype.card G : ℝ)⁻¹ := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    unfold walk at *
    simp only [run, step, ih, mul_sub, sum_sub_distrib, ← sum_mul, P.total, one_mul]

private lemma run_add (P : Law G) (f : G → ℝ) (s t : ℕ) :
    run P f (s + t) = run P (run P f s) t := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [← Nat.add_assoc, run, run, ih]

private lemma blocks (P : Law G) (η : ℝ) (L T b : ℕ) (he : 0 < η) (hT : 0 < T)
    (ht : 8 * (L : ℝ) ^ 2 ≤ η * T) (hr : Robust P η L) :
    (4 : ℝ) ^ b * energy (run P (initial G) (b * T)) ≤ 1 := by
  induction b with
  | zero => simpa [run] using initial_energy G
  | succ b ih =>
    have hc := contraction P η L T he hT ht hr (run P (initial G) (b * T))
      ((mass_run P _ _).trans (centered G))
    rw [Nat.succ_mul, run_add, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (4 : ℝ) ^ b)]

/-- A block bound on total variation from the identity. See `thm:mix`. -/
theorem mixing {G : Type} [Group G] [Fintype G] (P : Law G) (η : ℝ)
    (L T b : ℕ) (he : 0 < η) (hT : 0 < T) (ht : 8 * (L : ℝ) ^ 2 ≤ η * T)
    (hb : 16 * Fintype.card G ≤ 4 ^ b) (hr : Robust P η L) :
    tv (walk P (b * T)) ≤ 1 / 8 := by
  have h1 := blocks P η L T b he hT ht hr
  let f := run P (initial G) (b * T)
  have hb' : 16 * (Fintype.card G : ℝ) ≤ 4 ^ b := by exact_mod_cast hb
  have hm : 16 * (Fintype.card G : ℝ) * energy f ≤ 1 :=
    (mul_le_mul_of_nonneg_right hb' (energy_nonneg f)).trans h1
  have hc : (∑ x, |f x|) ^ 2 ≤ (Fintype.card G : ℝ) * energy f := by
    simpa [energy] using (sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1 : ℝ)) (fun x => |f x|))
  have hq : ∑ x, |f x| ≤ 1 / 4 := le_of_sq_le_sq (by linarith) (by norm_num)
  simp only [f, run_initial] at hq
  unfold tv
  linarith

end ShuffleCriterion
