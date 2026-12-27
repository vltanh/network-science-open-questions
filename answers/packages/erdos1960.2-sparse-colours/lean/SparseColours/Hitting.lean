module

public import SparseColours.Experiments

/-! A variance bound for the first prefix exceeding a monochromatic edge budget. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem charged_difference (r : ℕ) (x : Multiset (Pair V)) (e : Pair V) :
    feasible q r x - feasible q r (e ::ₘ x) = charged q r x e := by
  have hlo := opt_mono q (Multiset.le_cons_self x e)
  have hhi := opt_succ q x e
  unfold feasible charged fatal
  split_ifs <;> first | omega | norm_num

theorem total_difference (r : ℕ) {n : ℕ} (x : Multiset (Pair V))
    (ω : Fin n → Pair V) (e : Pair V) :
    total (feasible q r) x ω - total (feasible q r) (e ::ₘ x) ω =
      ∑ i, charged q r (history x ω i) e := by
  rw [total, total, ← Finset.sum_sub_distrib]
  simp only [history_insert, charged_difference]

theorem total_delay (hn : 2 ≤ Fintype.card V) (r : ℕ) {n : ℕ}
    (x : Multiset (Pair V)) (ω : Fin n → Pair V) :
    avg (fun e => (total (feasible q r) x ω - total (feasible q r) (e ::ₘ x) ω)^2) ≤
    total (activity q r) x ω ^ 2 := by
  have h := test_duration q hn r (history x ω) (fun _ => 1) (by intro i; norm_num) Finset.univ
  simp only [total_difference]
  simpa only [one_mul, total] using h

omit [NeZero q] in
theorem pair_nonempty (hn : 2 ≤ Fintype.card V) : Nonempty (Pair V) := by
  have h0 : 1 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have h : 0 < (Fintype.card (Pair V) : ℝ) := by
    rw [pair_normalise]
    exact mul_pos (by linarith) (by linarith)
  apply Fintype.card_pos_iff.mp
  exact_mod_cast h

theorem variance_step (hn : 2 ≤ Fintype.card V) (r n : ℕ)
    (x : Multiset (Pair V)) :
    variance (fun ω : Fin (n+1) → Pair V => total (feasible q r) x ω) ≤
      avg (fun e => variance (fun ω : Fin n → Pair V => total (feasible q r) (e ::ₘ x) ω)) +
      avg (fun ω : Fin n → Pair V => total (activity q r) x ω ^ 2) := by
  let := pair_nonempty hn
  let f := fun p : Pair V × (Fin n → Pair V) => total (feasible q r) (p.1 ::ₘ x) p.2
  rw [variance_equiv _ (Fin.consEquiv (fun _ : Fin (n+1) => Pair V))]
  have h :
      (fun p : Pair V × (Fin n → Pair V) =>
        total (feasible q r) x ((Fin.consEquiv (fun _ : Fin (n+1) => Pair V)) p)) =
      (fun p => feasible q r x + f p) := by
    funext p
    exact total_prepend _ _ p.1 p.2
  rw [h, variance_offset]
  refine (variance_omission f (total (feasible q r) x)).trans ?_
  exact add_le_add le_rfl (avg_le (fun ω => total_delay q hn r x ω))

omit [NeZero q] in
theorem avg_prepend {E : Type*} [Fintype E] {n : ℕ} (f : (Fin (n+1) → E) → ℝ) :
    avg f = avg fun e => avg fun ω : Fin n → E =>
      f ((Fin.consEquiv (fun _ : Fin (n+1) => E)) (e,ω)) := by
  rw [avg_equiv _ (Fin.consEquiv (fun _ : Fin (n+1) => E))]
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.mul_sum,
    mul_inv_rev]
  ring

theorem activity_step (r n : ℕ) (x : Multiset (Pair V)) :
    avg (fun e => avg (fun ω : Fin n → Pair V => total (activity q r) (e ::ₘ x) ω ^ 2)) ≤
      avg (fun ω : Fin (n+1) → Pair V => total (activity q r) x ω ^ 2) := by
  conv_rhs => rw [avg_prepend]
  apply avg_le
  intro e
  apply avg_le
  intro ω
  rw [total_prepend]
  apply pow_le_pow_left₀
  · exact Finset.sum_nonneg (fun _ _ => activity_nonneg q r _)
  · exact le_add_of_nonneg_left (activity_nonneg q r _)

theorem hit_variance (hn : 2 ≤ Fintype.card V) (r n : ℕ)
    (x : Multiset (Pair V)) :
    variance (fun ω : Fin (n+1) → Pair V => total (feasible q r) x ω) ≤
      (n+1 : ℝ) * avg (fun ω : Fin n → Pair V => total (activity q r) x ω ^ 2) := by
  induction n generalizing x with
  | zero =>
    let := pair_nonempty hn
    refine (variance_step q hn r 0 x).trans ?_
    have h (e : Pair V) :
        variance (fun ω : Fin 0 → Pair V => total (feasible q r) (e ::ₘ x) ω) = 0 := by
      simp [variance, total, history]
    simp [h]
  | succ n ih =>
    refine (variance_step q hn r (n+1) x).trans ?_
    have h := avg_le (fun e => ih (e ::ₘ x))
    rw [mul_avg] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (activity_step q r n x)
      (show 0 ≤ (n+1 : ℝ) by positivity))
    rw [Nat.cast_succ, add_mul (_ + 1) 1, one_mul]
    exact add_le_add_left h' _

end

end SparseColours
