module

public import EdgeOrders.Neighborhood
public import EdgeOrders.Enumeration
public import EdgeOrders.Terminal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

theorem degreeSeries_ge_one (q : ℕ) {z : ℝ} (hz : 0 < z) : 1 ≤ degreeSeries q z := by
  let f (j : Fin (q+1)) := z ^ j.val / (Nat.factorial j.val : ℝ)^2
  have h : f 0 = 1 := by simp [f]
  rw [← h]
  exact single_le_sum (f := f) (fun i _ => by unfold f; positivity) (mem_univ _)

theorem degreeSeries_mono (q : ℕ) {a z : ℝ} (ha : 0 < a) (haz : a ≤ z) :
    degreeSeries q a ≤ degreeSeries q z :=
  sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ha.le haz j.val) (sq_nonneg _)

variable {V : Type} [LinearOrder V] [Fintype V]

private def parameter (A : Finset V) (a z : ℝ) (v : V) : ℝ :=
  if v ∈ A then z else a

omit [Fintype V] in
private theorem parameter_pos (A : Finset V) {a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (v : V) :
    0 < parameter A a z v := by
  unfold parameter
  split
  · exact lt_of_lt_of_le ha haz
  exact ha

private theorem product_inside (A : Finset V) (a z : ℝ) (f : V → ℝ → ℝ) :
    (∏ v, f v (parameter A a z v)) =
      (∏ v ∈ A, f v z) * ∏ v ∈ Aᶜ, f v a := by
  rw [← prod_mul_prod_compl A]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [parameter, hi]
  exact prod_congr rfl fun i hi => by simp [parameter, mem_compl.mp hi]

private theorem degree_parameter (q r : ℕ) (G S : Finset (V × V)) (v : V)
    {a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hs : simple S) (hc : S.card = q)
    (hr : outside G S v ≤ r) :
    z^(2*q) ≤ (∏ u, parameter (closed G v) a z u ^ degree S u) * (z / a)^r := by
  have hpow := pow_le_pow_right₀ ((one_le_div ha).mpr haz) hr
  have hpos : 0 < ∏ u, parameter (closed G v) a z u ^ degree S u :=
    prod_pos fun u _ => pow_pos (parameter_pos _ ha haz u) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hpos.le)
  rw [product_inside _ _ _ (fun u w => w ^ degree S u)]
  unfold outside
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, div_pow]
  have hdeg := sum_add_sum_compl (closed G v) (degree S)
  rw [degree_sum hs, hc] at hdeg
  rw [← hdeg, pow_add]
  have hz := ha.trans_le haz
  field_simp
  exact le_rfl

private theorem series_parameter (A : Finset V) (q d : ℕ) {a z : ℝ}
    (ha : 0 < a) (haz : a ≤ z) (hd : A.card ≤ d+1) :
    (∏ u, degreeSeries q (parameter A a z u)) ≤
      degreeSeries q z ^ (d+1) * degreeSeries q a ^ (Fintype.card V - (d+1)) := by
  rw [product_inside _ _ _ (fun _ w => degreeSeries q w), prod_const, prod_const, card_compl]
  have ha' := degreeSeries_ge_one q ha
  have hz := degreeSeries_ge_one q (ha.trans_le haz)
  have hr : Fintype.card V - A.card ≤ (d+1-A.card) + (Fintype.card V - (d+1)) := by omega
  calc
    _ ≤ degreeSeries q z ^ A.card *
        degreeSeries q a ^ ((d+1-A.card) + (Fintype.card V - (d+1))) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha' hr)
        (pow_nonneg (by linarith) _)
    _ ≤ _ := by
      rw [pow_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
      conv_rhs => rw [← Nat.add_sub_of_le hd, pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (degreeSeries_mono q ha haz) _)
        (pow_nonneg (by linarith) _)

private theorem terminal_in_neighborhood (G S : Finset (V × V)) (q r : ℕ) (a z : ℝ)
    (hg : simple G) (hn : 0 < q) (ha : 0 < a) (haz : a ≤ z)
    (hs : S ⊆ G) (hc : S.card = q) (hb : available G S ≤ (q : ℝ) * r) :
    likelihood G S ≤
      (Nat.factorial (2*q) : ℝ) / 2^q * ((z/a)^r / z^(2*q)) *
        ∑ v, (∏ u, parameter (closed G v) a z u ^ degree S u) / degreeWeight (degree S) := by
  have hn' := card_pos.mp (hc.symm ▸ hn : 0 < S.card)
  obtain ⟨v,hv⟩ := neighborhood G S r hg hs hn' (by rw [hc]; exact hb)
  have hz := ha.trans_le haz
  have hw := degreeWeight_pos (degree S)
  have hfac : 0 < (Nat.factorial (2*q) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hterm := terminal G S hg hs
  rw [hc] at hterm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (a := v)
    (fun i _ => div_nonneg (prod_nonneg fun u _ =>
      pow_nonneg (parameter_pos _ ha haz _).le _) hw.le) (mem_univ v)) (by positivity))
  apply le_of_mul_le_mul_right _ hw
  rw [hterm, mul_assoc, div_mul_cancel₀ _ hw.ne']
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (finishBounds G S hg hs).2.trans ?_
  rw [div_mul_eq_mul_div, one_le_div (by positivity), mul_comm ((z/a)^r)]
  exact degree_parameter q r G S v ha haz (hg.sub hs) hc hv

/-- Upper bound on the combined likelihood of all specified nearly blocked terminal sets. See `eq:gf`. -/
theorem terminalBound (G : Finset (V × V)) (T : Finset (Finset (V × V)))
    (q d r : ℕ) (a z : ℝ) (hg : simple G) (hr : regular G d)
    (hn : 0 < q) (ha : 0 < a) (haz : a ≤ z)
    (h : ∀ S ∈ T, S ⊆ G ∧ S.card = q ∧ available G S ≤ (q : ℝ) * r) :
    (∑ S ∈ T, likelihood G S) ≤
      (Nat.factorial (2*q) : ℝ) / 2^q *
      ((Fintype.card V : ℝ) * pairings q * (z / a)^r / z^(2*q) *
        degreeSeries q z ^ (d+1) * degreeSeries q a ^ (Fintype.card V - (d+1))) := by
  let K := (Nat.factorial (2*q) : ℝ) / 2^q * ((z/a)^r / z^(2*q))
  let f (v : V) (S : Finset (V × V)) :=
    (∏ u, parameter (closed G v) a z u ^ degree S u) / degreeWeight (degree S)
  have hk : 0 ≤ K := by
    have hz := ha.trans_le haz
    unfold K
    positivity
  have hsum (v : V) : (∑ S ∈ T, f v S) ≤
      pairings q * (degreeSeries q z ^ (d+1) * degreeSeries q a ^ (Fintype.card V - (d+1))) := by
    have hcard := closed_card G v
    rw [hr v] at hcard
    exact le_trans (generating T q (parameter (closed G v) a z)
      (fun S hs => ⟨hg.sub (h S hs).1, (h S hs).2.1⟩) (parameter_pos _ ha haz))
      (mul_le_mul_of_nonneg_left (series_parameter _ _ _ ha haz hcard) (pairings_pos _).le)
  calc
    _ ≤ ∑ S ∈ T, K * ∑ v, f v S := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hs,hc,hb⟩ := h S hS
      exact terminal_in_neighborhood G S q r a z hg hn ha haz hs hc hb
    _ ≤ K * ∑ _v : V, pairings q *
        (degreeSeries q z ^ (d+1) * degreeSeries q a ^ (Fintype.card V - (d+1))) := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hsum v) hk
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold K
      ring

end EdgeOrders
