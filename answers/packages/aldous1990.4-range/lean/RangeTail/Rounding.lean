module

public import RangeTail.Walk

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace RangeTail

variable {V D : Type} [Fintype V] [Fintype D]

private def error (p : ℕ → V → ℝ) (q : ℝ) (m : ℕ) (s : Finset ℕ) (v : V) : ℝ :=
  (∑ i ∈ range m, p i v) - (∑ i ∈ s, p i v) / q

private lemma rounding_choice (x y δ m q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h : (1-q) * x + q * y ≤ 2 * δ * m) :
    x ≤ 2 * δ * m ∨ y ≤ 2 * δ * m := by
  by_contra! hc
  rcases eq_or_lt_of_le hq with rfl | hq'
  · linarith
  · linarith [mul_lt_mul_of_pos_left hc.2 hq',
      mul_le_mul_of_nonneg_left hc.1.le (sub_nonneg.mpr hq1)]

private lemma rounding (p : ℕ → V → ℝ) (m : ℕ) {q δ : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 < δ)
    (hp : ∀ i < m, ∀ v, 0 ≤ p i v ∧ p i v ≤ q * δ)
    (hs : ∀ i < m, ∑ v, p i v ≤ 1) :
    ∃ s ⊆ range m, (∑ v, (error p q m s v)^2) + δ / q * s.card ≤ 2 * δ * m := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp [error]⟩
  | succ m ih =>
    obtain ⟨s,hsub,h⟩ := ih (fun i hi => hp i (by omega)) (fun i hi => hs i (by omega))
    have hms : m ∉ s := fun h' => (Nat.lt_irrefl m) (mem_range.mp (hsub h'))
    have h2 (v : V) :
        (1-q) * (error p q (m+1) s v)^2 + q * (error p q (m+1) (insert m s) v)^2 ≤
        (error p q m s v)^2 + δ * p m v := by
      have hA := hp m (by omega) v
      have he : (1-q) * (error p q (m+1) s v)^2 + q * (error p q (m+1) (insert m s) v)^2 =
          (error p q m s v)^2 + (p m v)^2 / q - (p m v)^2 := by
        unfold error
        rw [sum_range_succ, sum_insert hms]
        field_simp
        ring
      rw [he]
      have hu : (p m v)^2 / q ≤ δ * p m v := by
        rw [div_le_iff₀ hq]
        nlinarith [mul_le_mul_of_nonneg_right hA.2 hA.1]
      linarith [sq_nonneg (p m v)]
    have hsum := sum_le_sum (s := univ) fun v _ => h2 v
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
    let L (t : Finset ℕ) := (∑ v, (error p q (m+1) t v)^2) + δ / q * t.card
    have hL : (1-q) * L s + q * L (insert m s) ≤ 2 * δ * ((m+1 : ℕ) : ℝ) := by
      unfold L
      rw [card_insert_of_notMem hms, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have he : (1-q) * (δ / q * s.card) + q * (δ / q * (s.card+1)) =
          δ / q * s.card + δ := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left (hs m (by omega)) hδ.le]
    rcases rounding_choice _ _ _ _ _ hq.le hq1 hL with h' | h'
    · exact ⟨s, hsub.trans (range_mono (by omega)), h'⟩
    · exact ⟨insert m s, insert_subset (mem_range.mpr (by omega))
        (hsub.trans (range_mono (by omega))), h'⟩

/-- Histogram length counts retained rows with multiplicity. -/
def length {m : ℕ} (f : D → Fin (m+1)) : ℕ := ∑ z, (f z).val

/-- A budget determined by a deterministic dictionary and a histogram. -/
def budget {m : ℕ} (T : D → V → ℝ) (q : ℝ) (f : D → Fin (m+1)) (v : V) : ℝ :=
  (∑ z, ((f z).val : ℝ) * T z v) / q

omit [Fintype V] in
lemma budget_nonneg {m : ℕ} {T : D → V → ℝ} (hT : ∀ z v, 0 ≤ T z v)
    {q : ℝ} (hq : 0 ≤ q) (f : D → Fin (m+1)) (v : V) : 0 ≤ budget T q f v :=
  div_nonneg (sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (hT z v)) hq

/-- The pathwise prediction budget admits a short histogram to linear accuracy. See `lem:budget`. -/
theorem budget_cover (T : D → V → ℝ) (g : ℕ → D) (m : ℕ) {q δ ρ A : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hδA : 2 * δ * A ≤ ρ^2) (hm : (m : ℝ) ≤ A * Fintype.card V)
    (hp : ∀ i < m, ∀ v, 0 ≤ T (g i) v ∧ T (g i) v ≤ q * δ)
    (hs : ∀ i < m, ∑ v, T (g i) v ≤ 1) :
    ∃ f : D → Fin (m+1), (length f : ℝ) ≤ 2 * q * m ∧
      ∑ v, |(∑ i ∈ range m, T (g i) v) - budget T q f v| ≤ ρ * Fintype.card V := by
  let p (i : ℕ) := T (g i)
  obtain ⟨s,hsub,h⟩ := rounding p m hq hq1 hδ hp hs
  let f (z : D) : Fin (m+1) := ⟨(s.filter (fun i => g i = z)).card, by
    have h1 := card_le_card ((filter_subset (fun i => g i = z) s).trans hsub)
    rw [card_range] at h1
    omega⟩
  have hlen : length f = s.card := by
    have hu := sum_fiberwise s g (fun _ => (1 : ℕ))
    simpa [length, f] using hu
  have hbud (v : V) : budget T q f v = (∑ i ∈ s, p i v) / q := by
    unfold budget
    congr 1
    rw [← sum_fiberwise s g]
    refine sum_congr rfl fun z _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [show p i = T z by unfold p; rw [(mem_filter.mp hi).2]]
  refine ⟨f, ?_, ?_⟩
  · rw [hlen]
    have h1 : δ / q * s.card ≤ 2 * δ * m :=
      (le_add_of_nonneg_left (sum_nonneg (fun v _ => sq_nonneg (error p q m s v)))).trans h
    field_simp at h1
    linarith
  · have h1 : ∑ v, (error p q m s v)^2 ≤ ρ^2 * Fintype.card V := by
      calc
        _ ≤ 2 * δ * m := (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ δ/q * s.card)).trans h
        _ ≤ 2 * δ * (A * Fintype.card V) := by gcongr
        _ ≤ ρ^2 * Fintype.card V := by rw [← mul_assoc]; gcongr
    have h2 (v : V) : 2 * ρ * |(∑ i ∈ range m, T (g i) v) - budget T q f v| ≤
        (error p q m s v)^2 + ρ^2 := by
      rw [hbud]
      have hl := sq_nonneg (|error p q m s v| - ρ)
      rw [sub_sq, sq_abs] at hl
      change 2 * ρ * |error p q m s v| ≤ _
      linarith
    have h3 := sum_le_sum (s := univ) (fun v _ => h2 v)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h3
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * ρ by positivity)).mp
    linarith

/-- The deterministic list of short histograms. -/
def cover (D : Type) [Fintype D] (m : ℕ) (q : ℝ) : Finset (D → Fin (m+1)) :=
  univ.filter fun f => (length f : ℝ) ≤ (2 : ℕ) * q * m

omit [Fintype V] in
private lemma histogram_weight (D : Type) [Fintype D] (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ f : D → Fin (m+1), (1-r)^(Fintype.card D) * r^(length f) ≤ 1 := by
  let t (_ : D) (i : Fin (m+1)) := (1-r) * r^i.val
  have hu (f : D → Fin (m+1)) : ∏ z, t z (f z) =
      (1-r)^(Fintype.card D) * r^(length f) := by
    simp only [t, prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, length]
  simp_rw [← hu]
  rw [← Fintype.prod_sum t]
  simp only [t, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => r^i), mul_neg_geom_sum,
    prod_const, card_univ]
  exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hr hr1)) (by linarith [pow_nonneg hr (m+1)])

omit [Fintype V] in
/-- Counting the short histograms with a geometric weight avoids factorial estimates. See `lem:count`. -/
theorem cover_bound (D : Type) [Fintype D] (m : ℕ) (q : ℝ) {x : ℝ} (hx : 0 < x) :
    ((cover D m q).card : ℝ) ≤
      exp (Fintype.card D * log (1+x) + 2*q*m * log (1+1/x)) := by
  let r := x / (1+x)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : exp (-log (1+x)) = 1-r := by
    rw [exp_neg, exp_log (by positivity)]
    unfold r
    field_simp
    ring
  have h2 : exp (-log (1+1/x)) = r := by
    rw [exp_neg, exp_log (by positivity)]
    unfold r
    field_simp
    ring
  let L := Fintype.card D * log (1+x) + 2*q*m * log (1+1/x)
  have hW (f : D → Fin (m+1)) (hf : f ∈ cover D m q) :
      exp (-L) ≤ (1-r)^(Fintype.card D) * r^(length f) := by
    rw [← h1, ← h2, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp]
    have h3 := mul_le_mul_of_nonneg_right (mem_filter.mp hf).2
      (log_nonneg (show (1:ℝ) ≤ 1 + 1/x by exact le_add_of_nonneg_right (by positivity)))
    unfold L
    linarith
  have hW' := sum_le_sum hW
  rw [sum_const, nsmul_eq_mul] at hW'
  have h3 := hW'.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ =>
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1) _) (pow_nonneg hr _))).trans
    (histogram_weight D m hr hr1))
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at h3
  exact h3

omit [Fintype V] in
lemma mem_cover {m : ℕ} {f : D → Fin (m+1)} {q : ℝ} (hf : (length f : ℝ) ≤ 2*q*m) :
    f ∈ cover D m q := mem_filter.mpr ⟨mem_univ _,hf⟩

end RangeTail
