module

public import DirectedKernels.Truncation

public section

namespace DirectedKernels

variable {V E : Type*} [DecidableEq E] [Fintype V] [Fintype E]
  {K : Heart V E} {w : E → ℕ} {r s d a : ℕ}

lemma reserve (hsize : Fintype.card E = Fintype.card V + r) (h : Strong K)
    (hw : ∀ e, 0 < w e)
    (hr : ∀ (C : Finset E) (b : ℕ), 2 * r ≤ 2 * C.card + b → b ≤ 2 →
      d ≤ (∑ e ∈ C, w e) + b) : Allows K w d (total w) := by
  apply sufficient hw
  apply Tests.from_strong h
  intro x y A c hf hb hc
  obtain ⟨l, hl⟩ := h.1 x y
  obtain ⟨m, hm, hs, _⟩ := simplify w hl
  obtain ⟨hk, ha⟩ := omitted hsize hm hs hf hb
  have ht := hr _ c hk hc
  specialize ha w
  exact ⟨m, hm, by omega⟩

theorem long_bound (hr : 1 ≤ r) (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (ha : 2 ≤ a) (hw : ∀ e, a ≤ w e) :
    Allows K w ((r - 1) * a + 2) (total w) := by
  refine reserve hsize h (fun e => lt_of_lt_of_le (by omega : 0 < a) (hw e)) ?_
  intro C b hc hb
  have hh : C.card * a ≤ ∑ e ∈ C, w e := by
    simpa using C.card_nsmul_le_sum w a (fun e _ => hw e)
  by_cases he : b = 2
  · have := Nat.mul_le_mul_right a (show r - 1 ≤ C.card by omega)
    omega
  · have hf := Nat.mul_le_mul_right a (show (r - 1) + 1 ≤ C.card by omega)
    rw [Nat.succ_mul] at hf
    omega

theorem all_long (hr : 1 ≤ r) (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 2 ≤ w e) : Threshold K w r r := by
  have hh := long_bound hr hsize h le_rfl hw
  rw [show (r - 1) * 2 + 2 = r + r by omega] at hh
  exact hh

/-- Failure leaves a bounded total length on many links of the heart. -/
theorem failure (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 0 < w e) (hn : ¬ Threshold K w r s) :
    ∃ (C : Finset E) (b : ℕ), 2 * r ≤ 2 * C.card + b ∧ b ≤ 2 ∧
      (∑ e ∈ C, w e) + b < r + s := by
  by_contra ht
  apply hn
  refine reserve hsize h hw ?_
  intro C b hc hb
  exact Nat.le_of_not_lt fun hf => ht ⟨C, b, hc, hb, hf⟩

theorem ceiling (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 0 < w e) : Threshold K w r 0 := by
  refine reserve hsize h hw ?_
  intro C b hc hb
  have hh : C.card ≤ ∑ e ∈ C, w e := by
    simpa using C.card_nsmul_le_sum w 1 (fun e _ => hw e)
  omega

end DirectedKernels
