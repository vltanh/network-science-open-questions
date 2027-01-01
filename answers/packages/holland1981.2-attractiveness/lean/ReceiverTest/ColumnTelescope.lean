module

public import ReceiverTest.ColumnExchange

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

variable {n : ℕ}

def mixtureValue (x : Fin n → ℝ) (b : ℝ) (j : Fin n) (s : Finset (Fin n)) (w : Draws n) :=
  extendedRem (∑ i, x i) (mixed x b j s univ w)

lemma mixture_insert (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (s : Finset (Fin n)) :
    mixtureValue x b j (insert i s) = fun w =>
      extendedRem (∑ k, x k) (mixed x b j s (univ.erase i) w + input x b i j w) := by
  funext w
  rw [mixtureValue,mixed_full_eq x b j (insert i s) i w]
  have hm : mixed x b j (insert i s) (univ.erase i) w = mixed x b j s (univ.erase i) w := by
    refine sum_congr rfl fun k hk => ?_
    simp [summand,(mem_erase.mp hk).1]
  simp [hm,summand]

lemma mixture_missing (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
    mixtureValue x b j s = fun w =>
      extendedRem (∑ k, x k) (mixed x b j s (univ.erase i) w + poissonInput x i j w) := by
  funext w
  rw [mixtureValue,mixed_full_eq x b j s i w]
  simp [summand,hi]

lemma exchangeFactor_pos (C : ℝ) : 0 < exchangeFactor C := by
  unfold exchangeFactor budget width
  positivity

namespace Control

variable {x : Fin n → ℝ} {b C r : ℝ} (h : Control x b C r)
include h

lemma mixture_integrable (j : Fin n) (s : Finset (Fin n)) :
    Integrable (mixtureValue x b j s) (experiment x b) := by
  have hm : MemLp (mixtureValue x b j s) 2 (experiment x b) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (h.mixed_square j s).integrable
  exact hm.integrable (by norm_num)

lemma exchange_mean (i j : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
    |(∫ w, mixtureValue x b j (insert i s) w ∂experiment x b) -
      (∫ w, mixtureValue x b j s w ∂experiment x b)| ≤
      exchangeFactor C/r^3 * localCost x C r i j := by
  let S := mixed x b j s (univ.erase i)
  let L := fun w => extendedSlope (∑ k, x k) (S w) * (input x b i j w - poissonInput x i j w)
  have he : |∫ w, mixtureValue x b j (insert i s) w - mixtureValue x b j s w - L w
      ∂experiment x b| ≤ exchangeFactor C/r^3 * localCost x C r i j := by
    rw [mixture_insert x b i j s,mixture_missing x b i j s hi]
    exact h.one_step i j s
  have h₁ := h.mixture_integrable j (insert i s)
  have h₂ := h.mixture_integrable j s
  have h₃ : Integrable (fun w => mixtureValue x b j (insert i s) w - mixtureValue x b j s w)
      (experiment x b) := h₁.sub h₂
  have hl : Integrable L (experiment x b) := (h.linear_mean i j s).1
  have h₀ : (∫ w, L w ∂experiment x b) = 0 := (h.linear_mean i j s).2
  rw [integral_sub h₃ hl,integral_sub h₁ h₂,h₀,sub_zero] at he
  exact he

lemma telescope (j : Fin n) (s : Finset (Fin n)) :
    |(∫ w, mixtureValue x b j s w ∂experiment x b) -
      (∫ w, mixtureValue x b j ∅ w ∂experiment x b)| ≤
      exchangeFactor C/r^3 * ∑ i ∈ s, localCost x C r i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,mul_add]
    exact (abs_sub_le _ (∫ w, mixtureValue x b j s w ∂experiment x b) _).trans
      (add_le_add (h.exchange_mean i j s hi) ih)

lemma full_exchange (j : Fin n) :
    |(∫ w, columnValue x b j w ∂experiment x b) -
      (∫ w, mixtureValue x b j ∅ w ∂experiment x b)| ≤
      exchangeFactor C*costFactor C*r/n := by
  have hr := h.rpos
  refine (h.telescope j univ).trans ?_
  have hp := div_nonneg (exchangeFactor_pos C).le (pow_nonneg hr.le 3)
  refine (mul_le_mul_of_nonneg_left (h.sum_local j) hp).trans_eq ?_
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  field_simp

end Control

end ColumnCenter

end ReceiverTest
