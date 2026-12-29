module

public import PottsCover.Charge

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

variable (G : SimpleGraph V) (g : ℝ) {C : Finset V} {u : V}

lemma price_total (hc : 2 ≤ C.card) :
    (∑ v ∈ C, price G g C v) = C.card - (low G g C).card/(2:ℝ) := by
  have hl := low_sub G g C
  have h₁ : (∑ v ∈ C \ low G g C, price G g C v) = ((C \ low G g C).card : ℝ) := by
    rw [← mul_one (((C \ low G g C).card) : ℝ), ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    simp [price, hc, (mem_sdiff.mp hv).2]
  have h₂ : (∑ v ∈ low G g C, price G g C v) = (low G g C).card * (1/2:ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => by simp [price, hc, hv]
  rw [← sum_sdiff hl, h₁, h₂, card_diff hl]
  ring

lemma ordinary (hd : Dense G g C) :
    (1-g) * (C.card - (low G g C).card - ((around G g C).card : ℝ)) ≤
      ∑ v ∈ (C \ low G g C) \ around G g C, slack G g C v := by
  rw [← card_diff (low_sub G g C), ← card_diff (around_sub G g hd), mul_comm,
    ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun v hv => high_slack G g v (mem_sdiff.mp hv).1

lemma group_bound (hg : 0 < g) (hc : 2 ≤ C.card) (hd : Dense G g C)
    (hu : u ∈ low G g C)
    (h : (low G g C).card ≤ 2 * (around G g C).card ∨ 2 ≤ deg G C u) :
    (1-g) * (∑ v ∈ C, price G g C v) ≤ 2 * score G g C := by
  rw [price_total G g hc, ← accounting, ← sum_sdiff (low_sub G g C),
    ← sum_sdiff (around_sub G g hd)]
  linarith [group_cost G g hg hd hu h, ordinary G g hd]

lemma low_has_neighbor (hg : 0 < g) (hd : Dense G g C) (hc : 2 ≤ C.card)
    (hu : u ∈ low G g C) : 0 < (around G g C).card := by
  have hx := (inequalities G g C hd).1 u (low_sub G g C hu)
  unfold slack at hx
  have hc' : (2:ℝ) ≤ C.card := by exact_mod_cast hc
  rw [← around_degree G g hu] at hx
  by_contra! hempty
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hempty)
  rw [he] at hx
  simp only [deg, sum_empty] at hx
  nlinarith

lemma sparse_price (c l g : ℝ) (hc : 3 ≤ c) (hl : 2 ≤ l) (hlt : g < 1)
    (hd : g * (c-1) ≤ 1) : (1-g)*(c-l/2) ≤ 2*(c-1) - g*c*(c-1) := by
  have h₁ : (1-g)*(c-l/2) ≤ (1-g)*(c-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ c-1 by linarith)
  linarith

/-- The cost of the block prices is bounded by twice the block score. See `thm:cost`. -/
theorem blockCost {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hlt : g < 1) (hd : Dense G g C) :
    (1-g) * (∑ v ∈ C, price G g C v) ≤ 2 * score G g C := by
  by_cases hc : 2 ≤ C.card
  · by_cases hn : (low G g C).Nonempty
    · obtain ⟨u, hu⟩ := hn
      by_cases h : (low G g C).card ≤ 2*(around G g C).card ∨ 2 ≤ deg G C u
      · exact group_bound G g hg hc hd hu h
      push Not at h
      have hq := low_has_neighbor G g hg hd hc hu
      have hl : 3 ≤ (low G g C).card := by omega
      have hsize := le_trans hl (card_le_card (low_sub G g C))
      have he : deg G C u ≤ 1 := by
        have hu' := h.2
        rw [deg_nat] at hu' ⊢
        norm_cast at hu' ⊢
        omega
      have ht := (inequalities G g C hd).1 u (low_sub G g C hu)
      unfold slack at ht
      rw [price_total G g hc]
      refine le_trans (sparse_price _ _ _ (by exact_mod_cast hsize)
        (by exact_mod_cast (show 2 ≤ (low G g C).card by omega)) hlt (by linarith)) ?_
      unfold score
      linarith [spanning G g C hg hd]
    · have he := not_nonempty_iff_eq_empty.mp hn
      rw [price_total G g hc, he, card_empty, Nat.cast_zero, zero_div, sub_zero,
        ← accounting, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => high_slack G g v (by simp [he, hv])
  · rw [← accounting]
    simp only [price, hc, ↓reduceIte, sum_const_zero, mul_zero]
    exact sum_nonneg (inequalities G g C hd).1

end PottsCover
