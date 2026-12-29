module

public import EdgeOrders.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

theorem pairing_factorial (q : ℕ) :
    (Nat.factorial (2 * q) : ℝ) / 2^q = (Nat.factorial q : ℝ) * pairings q := by
  induction q with
  | zero => simp [pairings]
  | succ k ih =>
    unfold pairings at *
    rw [Nat.mul_succ, prod_range_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    field_simp at ih ⊢
    rw [ih]
    ring

theorem pairing_step (k : ℕ) :
    (Nat.factorial (2 * (k+1)) : ℝ) / 2^(k+1) =
      pairCount (k+1) * ((Nat.factorial (2*k) : ℝ) / 2^k) := by
  rw [pairing_factorial, pairing_factorial, Nat.factorial_succ]
  unfold pairCount pairings
  rw [prod_range_succ]
  push_cast
  ring

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G S : Finset (V × V)}

theorem finish_step (G : Finset (V × V)) (hn : S.Nonempty) :
    finish G S = ∑ e ∈ S, ways S e / available G S * finish G (S.erase e) :=
  orderSum_step _ hn

theorem available_clique (hg : simple G) (hs : S ⊆ G) (hc : saturated G S) :
    (∑ e ∈ S, ways S e) = available G S := by
  refine sum_subset (eligible_subset hg hs) ?_
  intro i hi hn
  obtain ⟨hlt,hno⟩ := (eligible_mem _ _).mp hi
  have hz : degree S i.1 = 0 ∨ degree S i.2 = 0 := by
    by_contra! h
    exact hno (mem_sdiff.mpr
      ⟨hc i hlt (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2), hn⟩)
  rcases hz with h | h <;> simp [ways, h]

/-- Every valid target can be completed with a positive probability at most one. -/
theorem finishBounds (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    0 < finish G S ∧ finish G S ≤ 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · simp [h0, finish, orderSum_empty]
    rw [finish_step G hn]
    have ha := available_pos hg hs hn
    constructor
    · exact sum_pos (fun i hi =>
        mul_pos (div_pos (lt_of_lt_of_le zero_lt_one (ways_at_least_one hi)) ha)
          (ih _ (erase_ssubset hi) ((erase_subset i S).trans hs)).1) hn
    calc
      _ ≤ ∑ e ∈ S, ways S e / available G S :=
        sum_le_sum fun i hi => mul_le_of_le_one_right
          (div_nonneg (ways_nonneg S i) ha.le)
          (ih _ (erase_ssubset hi) ((erase_subset i S).trans hs)).2
      _ ≤ 1 := by
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [← div_eq_mul_inv]
        exact (div_le_one ha).mpr (sum_le_sum_of_subset_of_nonneg
          (eligible_subset hg hs) fun i _ _ => ways_nonneg _ _)

/-- A residual set supported on a clique completes the target with probability one. -/
theorem cliqueCompletion (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G)
    (hc : saturated G S) : finish G S = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · simp [h0, finish, orderSum_empty]
    rw [finish_step G hn]
    calc
      _ = ∑ e ∈ S, ways S e / available G S := by
        refine sum_congr rfl fun i hi => ?_
        have hc' : saturated G (S.erase i) := fun e lt h₁ h₂ =>
          hc e lt (h₁.trans_le (degree_mono (erase_subset _ _) _))
            (h₂.trans_le (degree_mono (erase_subset _ _) _))
        rw [ih _ (erase_ssubset hi) ((erase_subset i S).trans hs) hc', mul_one]
      _ = 1 := by
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [available_clique hg hs hc, mul_inv_cancel₀ (available_pos hg hs hn).ne']

/-- Terminal order identity. The uniform ordered terminal set supplies the reciprocal falling factorial in `eq:terminal`. -/
theorem terminal (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    likelihood G S * degreeWeight (degree S) =
      (Nat.factorial (2 * S.card) : ℝ) / 2^S.card * finish G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · simp [h0, likelihood, finish, orderSum_empty, degreeWeight, degree, incident]
    have hstep : likelihood G S =
        ∑ e ∈ S, pairCount S.card / available G S * likelihood G (S.erase e) :=
      orderSum_step _ hn
    rw [hstep, finish_step G hn, sum_mul, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have heq := ih _ (erase_ssubset he) ((erase_subset _ _).trans hs)
    have hc : S.card = (S.erase e).card + 1 := by
      rw [card_erase_of_mem he, Nat.sub_add_cancel (card_pos.mpr hn)]
    rw [degreeWeight_erase (hg.sub hs) he]
    rw [hc, pairing_step, div_eq_mul_inv (pairCount _)]
    linear_combination pairCount ((S.erase e).card + 1) * (available G S)⁻¹ * ways S e * heq

/-- The unrestricted pairing factor times the mean of the denominator ratios. -/
theorem fullOrder (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    finish G G =
      (Nat.factorial d : ℝ) ^ Fintype.card V / pairings G.card *
        (likelihood G G / (Nat.factorial G.card : ℝ)) := by
  have hm : degreeWeight (degree G) = (Nat.factorial d : ℝ) ^ Fintype.card V := by
    unfold regular at hr
    simp [degreeWeight, hr]
  have ht := terminal G G hg (Subset.refl _)
  rw [pairing_factorial, hm] at ht
  have hp := pairings_pos G.card
  have hf : 0 < (Nat.factorial G.card : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  linarith

end EdgeOrders
