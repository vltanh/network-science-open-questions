module

public import BridgeRows.Sampling

@[expose] public section
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace
open scoped Classical
noncomputable section

namespace BridgeRows

variable {I Y Z S H : Type} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Y} {ν : Measure Z} {w A : I → Y → ℝ} {B : I → Lp ℝ 2 μ}
  {c g L M : ℝ} {b : I → H} {letter : Z → I → S} {v : Z → I → H}

/-- At least half the errors stay below the threshold. See `lem:survivors`. -/
theorem survivors [Fintype I] (r : I → H) {u : ℝ} (hu : 0 < u)
    (hr : 2 * loss r ≤ Fintype.card I * u) :
    Fintype.card I ≤ 2 * (univ.filter (fun i => ‖r i‖^2 < u)).card := by
  let p i := ‖r i‖^2 < u
  let D := univ.filter fun i => ¬ p i
  have he : (D.card : ℝ) * u ≤ loss r :=
    calc
      _ = ∑ _i ∈ D, u := by simp
      _ ≤ ∑ i ∈ D, ‖r i‖^2 := sum_le_sum fun i hi =>
        le_of_not_gt (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
        rw [← real_inner_self_eq_norm_sq]
        exact real_inner_self_nonneg
  have hhalf : 2 * D.card ≤ Fintype.card I := by
    have h : 2 * (D.card : ℝ) ≤ Fintype.card I :=
      le_of_mul_le_mul_right (by linarith) hu
    exact_mod_cast h
  have hsplit : (univ.filter p).card + D.card = Fintype.card I :=
    (card_filter_add_card_filter_not (s := univ) p).trans card_univ
  change Fintype.card I ≤ 2 * (univ.filter p).card
  omega

/-- Equal approximations with small errors force vectors to be close. See `lem:collision`. -/
theorem collision {x y z : H} {m : ℕ} {d : ℝ}
    (hx : ‖z - (m : ℝ) • x‖^2 < (m : ℝ)^2 * d / 4)
    (hy : ‖z - (m : ℝ) • y‖^2 < (m : ℝ)^2 * d / 4) (hm : 0 < m) :
    ‖x-y‖^2 < d := by
  have h : ‖(m : ℝ) • (x-y)‖ ≤ ‖z - (m : ℝ) • y‖ + ‖z - (m : ℝ) • x‖ := by
    simpa only [smul_sub, sub_sub_sub_cancel_left] using
      norm_sub_le (z - (m : ℝ) • y) (z - (m : ℝ) • x)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)] at h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht := pow_le_pow_left₀ (mul_nonneg hm'.le (norm_nonneg _)) h 2
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (m : ℝ))
  nlinarith [sq_nonneg (‖z - (m : ℝ) • x‖ - ‖z - (m : ℝ) • y‖)]

/-- Separated means require distinct codes on at least half the family. See `thm:packing`. -/
theorem packing [Fintype I] [Fintype S] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) {d : ℝ} (hd : 0 < d)
    (hs : ∀ i j, i ≠ j → d ≤ ‖b i - b j‖^2)
    {m : ℕ} (hm : 0 < m) (hm' : 8*M^2 ≤ (m : ℝ)*d) :
    Fintype.card I ≤ 2 * Fintype.card S ^ m := by
  obtain ⟨tag, a, ht, hl⟩ := compress e m
  let u := (m : ℝ)^2 * d / 4
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < u := by unfold u; positivity
  let G := univ.filter fun i => ‖residual b a m i‖^2 < u
  have hcard : Fintype.card I ≤ 2 * G.card := by
    apply survivors _ hu
    unfold u
    nlinarith only [hl, mul_le_mul_of_nonneg_left hm'
      (show (0 : ℝ) ≤ m * (Fintype.card I : ℝ) by positivity)]
  have hc : G.card ≤ (univ : Finset (Fin m → S)).card := by
    apply card_le_card_of_injOn tag (fun _ _ => mem_univ _)
    intro i hi j hj heq
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change ‖a i - (m : ℝ) • b i‖^2 < u at hi'
    change ‖a j - (m : ℝ) • b j‖^2 < u at hj'
    rw [ht i j heq] at hi'
    by_contra hne
    exact (hs i j hne).not_gt (collision (d := d) hi' hj' hm)
  have hx : G.card ≤ Fintype.card S ^ m := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using hc
  exact hcard.trans (Nat.mul_le_mul_left _ hx)

/-- The two-point comparison gives an explicit bound on the number of rows. See `thm:rowbound`. -/
theorem rowBound [Fintype I] [Fintype S] [IsProbabilityMeasure ν]
    (h : Rows μ w A B c g L)
    {V : Z → I → Lp ℝ 2 μ} (e : Encoding ν B letter V M)
    {m : ℕ} (hm : 0 < m) (hm' : 8*L*M^2 ≤ (m : ℝ)*g^3) :
    Fintype.card I ≤ 2 * Fintype.card S ^ m := by
  have hl := h.slope
  have hg := h.gap
  apply packing e (show 0 < g^3 / L by positivity) _ hm
  · rw [← mul_div_assoc, le_div_iff₀ hl]
    nlinarith only [hm']
  · intro i j hij
    rw [div_le_iff₀ hl, mul_comm]
    exact separated h hij

end BridgeRows
