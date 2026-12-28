module

public import PseudoCuts.Row

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem exists_positive {α : Type} [Fintype α] {f : α → ℕ} (h : 0 < total f) :
    ∃ x, 0 < f x := by
  by_contra hn
  have e : total f = 0 := sum_eq_zero fun i _ ↦
    Nat.eq_zero_of_not_pos fun p ↦ hn ⟨i, p⟩
  omega

theorem total_even (h : Valid G) : Even (total (degree G)) := by
  induction hn : total (degree G) using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hn' : n = 0
    · simp [hn']
    have p : 0 < total (degree G) := by omega
    obtain ⟨i, hi⟩ := exists_positive p
    obtain ⟨j, hj⟩ := exists_positive (f := G i) hi
    have hl := edge_le h hj
    have hm := total_decrement (degree_mono hl)
    rw [← degree_sub hl, hn] at hm
    have he := ih _ (show total (degree (G - edge i j)) < n by omega)
      (h.sub (valid_edge i j)) rfl
    rw [← hm]
    exact he.add (even_two)

theorem scaled_zero (h : total d = 0) : scaled d = 1 := by
  have hz (i : V) : d i = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans h.le)
  have q : graphs d = {0} := by
    ext G
    rw [mem_graphs, mem_singleton]
    constructor
    · intro e
      ext i j
      exact Nat.eq_zero_of_le_zero ((entry_le G i j).trans
        (((congrFun e.2 i).trans (hz i)).le))
    · rintro rfl
      exact ⟨⟨fun _ _ ↦ rfl, fun _ ↦ Even.zero⟩, funext fun i ↦ by simp [degree, hz]⟩
  simp [scaled, q, coeff, hz]

theorem scaled_step {n L M : ℕ} (hd : ∀ i, d i ≤ R) (hn : total d = n + 2)
    (hr : ∀ i j, degree (edge i j) ≤ d →
      L ≤ scaled (d - degree (edge i j)) ∧ scaled (d - degree (edge i j)) ≤ M) :
    (n + 1) * L ≤ scaled d ∧
      (n + 2) * scaled d ≤ (n + 2 + penalty R) * (n + 1) * M := by
  obtain ⟨i, hi⟩ := exists_positive (f := d) (by omega)
  have hv : unitAt i ≤ d := by
    intro j
    by_cases e : j = i
    · subst j
      simpa [unitAt] using (show 1 ≤ d i by omega)
    · simp [unitAt, e]
  have a := total_sub hv
  rw [total_unit, hn] at a
  have e : (∑ j, (d - unitAt i) j) = n + 1 :=
    show total (d - unitAt i) = n + 1 by omega
  have step (j : V) : d i * (d - unitAt i) j * L ≤ freq d i j * coeff d ∧
      freq d i j * coeff d ≤ d i * (d - unitAt i) j * M := by
    by_cases h : degree (edge i j) ≤ d
    · rw [freq_eq h, remove_edge h]
      obtain ⟨l, u⟩ := hr i j h
      unfold scaled at l u
      constructor
      · exact (Nat.mul_le_mul_left (d i * (d - unitAt i) j) l).trans_eq (by ring)
      · exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (d i * (d - unitAt i) j) u)
    · have z := Nat.eq_zero_of_not_pos (mt (step_pos hi).mpr h)
      simp [z, empty_at h]
  have l := sum_le_sum (s := univ) fun j _ ↦ (step j).1
  have u := sum_le_sum (s := univ) fun j _ ↦ (step j).2
  rw [← sum_mul, ← mul_sum, e, ← sum_mul] at l
  rw [← sum_mul, ← sum_mul, ← mul_sum, e] at u
  obtain ⟨ll, uu⟩ := frequency_rows hd hi
  rw [hn] at uu
  unfold scaled
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hi
    exact le_trans (le_of_eq (mul_assoc _ _ _).symm)
      ((l.trans (Nat.mul_le_mul_right _ ll)).trans_eq (mul_assoc _ _ _))
  · apply Nat.le_of_mul_le_mul_left _ hi
    calc
      _ = (n + 2) * (d i * #(graphs d)) * coeff d := by ring
      _ ≤ (n + 2 + penalty R) * (∑ j, freq d i j) * coeff d := Nat.mul_le_mul_right _ uu
      _ = (n + 2 + penalty R) * ((∑ j, freq d i j) * coeff d) := mul_assoc _ _ _
      _ ≤ _ := (Nat.mul_le_mul_left _ u).trans_eq (by ring)

theorem polynomial_step (n a : ℕ) :
    (n + 2 + a) * (n + 1) ^ a ≤ (n + 2) * (n + 3) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ _ a]
    have h := Nat.mul_le_mul_right (n + 3) ih
    nlinarith only [h, Nat.zero_le ((n + 1) ^ a), Nat.zero_le (n * (n + 1) ^ a),
      Nat.zero_le (a * (n + 1) ^ a)]

def pairings : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 1) * pairings n

theorem factorial_pair (n : ℕ) (he : Even n) :
    n.factorial ≤ (n + 1) * pairings n ^ 2 ∧ pairings n ^ 2 ≤ n.factorial := by
  obtain ⟨m, rfl⟩ := he
  induction m with
  | zero => simp [pairings]
  | succ m ih =>
    rw [show m + 1 + (m + 1) = m + m + 2 by omega, pairings, Nat.factorial_succ,
      Nat.factorial_succ (m + m)]
    constructor
    · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih.1)).trans (by
        nlinarith only [Nat.zero_le (((m + m + 1) * pairings (m + m)) ^ 2)])
    · rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul (by nlinarith) ih.2

theorem pairing_envelope (hd : ∀ i, d i ≤ R) (he : Even (total d)) :
    pairings (total d) ≤ scaled d ∧
      scaled d ≤ (total d + 1) ^ penalty R * pairings (total d) := by
  induction hn : total d using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rw [hn] at he
    match n with
    | 0 => simp [scaled_zero hn, pairings]
    | 1 => simp at he
    | n + 2 =>
      have step := scaled_step (L := pairings n) (M := (n + 1) ^ penalty R * pairings n)
        hd hn (fun i j h ↦ by
          have hv := total_decrement h
          have e : total (d - degree (edge i j)) = n := by omega
          have he' : Even (total (d - degree (edge i j))) := by
            rw [e]
            obtain ⟨a, ha⟩ := he
            exact ⟨a - 1, by omega⟩
          exact ih n (by omega) (fun x ↦ (Nat.sub_le _ _).trans (hd x)) he' e)
      rw [pairings]
      refine ⟨step.1, Nat.le_of_mul_le_mul_left ?_ (show 0 < n + 2 by omega)⟩
      exact step.2.trans (by
        have q := Nat.mul_le_mul_right ((n + 1) * pairings n) (polynomial_step n (penalty R))
        rw [show n + 2 + 1 = n + 3 by rfl]
        nlinarith only [q])

/-- The degree factorial normalization has a polynomial envelope. See `lem:envelope`. -/
theorem envelope (R : ℕ) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, d i ≤ R) →
      Even (∑ i, d i) →
      let N := ∑ i, d i
      let A := #(graphs d) * ∏ i, (d i).factorial
      N.factorial ≤ (N + 1) * A ^ 2 ∧ A ^ 2 ≤ (N + 1) ^ B * N.factorial := by
  refine ⟨2 * penalty R, ?_⟩
  intro V _ d hd he
  change (total d).factorial ≤ (total d + 1) * scaled d ^ 2 ∧
    scaled d ^ 2 ≤ (total d + 1) ^ (2 * penalty R) * (total d).factorial
  obtain ⟨lo, hi⟩ := pairing_envelope hd he
  obtain ⟨l, u⟩ := factorial_pair (total d) he
  refine ⟨l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)),
    (Nat.pow_le_pow_left hi 2).trans ?_⟩
  rw [mul_pow, mul_comm 2, pow_mul]
  exact Nat.mul_le_mul_left _ u

end PseudoCuts
