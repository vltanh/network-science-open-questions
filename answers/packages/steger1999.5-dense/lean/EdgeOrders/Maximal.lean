module

public import EdgeOrders.Clique
public import EdgeOrders.Boundary

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G I : Finset (V × V)} {d : ℕ} {e : V × V}

private theorem boundary_lower (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+4 ≤ G.card) (hs : saturated G I) (he : e ∈ G \ I) :
    (Nat.factorial (2*I.card) : ℝ) /
        (2^I.card * G.card.descFactorial (I.card+1) * degreeWeight (degree I)) *
        boundaryProduct G (insert e I) d * G.card.factorial ≤
      ∑ π ∈ boundary G I e, ∏ t ∈ Ioc 0 G.card, ratio G (residualSet π t) := by
  have hj := insert_subset (mem_sdiff.mp he).1 hi
  have hjc := card_insert_of_notMem (mem_sdiff.mp he).2
  have hjt := card_le_card hj
  rw [hjc] at hjt
  have hp := degreeWeight_pos (degree I)
  have hk : 0 < (G.card.descFactorial (I.card+1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hjt)
  have he' : 0 < ((I.card+1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hh := terminal G I hg hi
  rw [cliqueCompletion G I hg hi hs,mul_one] at hh
  have heq := (eq_div_iff hp.ne').mpr hh
  apply le_of_mul_le_mul_left _ he'
  rw [boundaryAverage G I e hi he (ratio G)]
  change _ ≤ _ * likelihood G I
  rw [heq]
  have ht (t) (h : t ∈ Ioc I.card G.card) : 0 < t ∧ (insert e I).card ≤ t ∧ t ≤ G.card := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (prefix_bound hg hr hj (by omega) _ ht) (by positivity))
  have hioc : Icc (I.card+1) G.card = Ioc I.card G.card := by
    ext t
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [fiberCard G (insert e I) hj, boundaryProduct, hjc, hioc,
    ← Nat.factorial_mul_descFactorial hjt, Nat.cast_mul,Nat.cast_mul]
  field_simp
  exact le_rfl

/-- Sum disjoint contributions of maximal terminal subsets of a fixed clique. -/
theorem maximalLower (G Q : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hq : Q ⊆ G) (A : Finset (Finset (V × V)))
    (ha : ∀ I ∈ A, I ⊆ Q ∧ I.card+4 ≤ G.card ∧ saturated G I) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card *
      (∑ I ∈ A, (Nat.factorial (2*I.card) : ℝ) /
        (2^I.card * G.card.descFactorial (I.card+1) * degreeWeight (degree I)) *
          ∑ e ∈ G \ Q, boundaryProduct G (insert e I) d) ≤ finish G G := by
  rw [fullOrder G d hg hr]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (pairings_pos _).le)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  change _ ≤ orderSum (fun S _ => ratio G S) G
  rw [orderRanks G G.card rfl (ratio G),sum_mul]
  apply le_trans _ (boundary_family G Q A (fun I hi => (ha I hi).1) _ ?_)
  · refine sum_le_sum (fun I hi => ?_)
    obtain ⟨hs,hc,ht⟩ := ha I hi
    rw [mul_sum,sum_mul]
    refine sum_le_sum (fun e he => ?_)
    have he' := mem_sdiff.mp he
    exact boundary_lower hg hr (hs.trans hq) hc ht
      (mem_sdiff.mpr ⟨he'.1,fun h => he'.2 (hs h)⟩)
  · intro π
    refine prod_nonneg (fun t ht => ?_)
    have hn : 0 < (residualSet π t).card := by
      rw [residual_card π (mem_Ioc.mp ht).2]
      exact (mem_Ioc.mp ht).1
    exact div_nonneg (pairCount_pos hn).le
      (available_pos hg (residual_subset π t) (card_pos.mp hn)).le

end EdgeOrders
