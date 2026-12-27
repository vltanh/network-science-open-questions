module

public import VirialSigns.Triangle

/-! Continuation of nonsplittable Penrose trees by a new level. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section


private def G (x : ℝ) := (x^3)^2 - x^3 + 9/16*x^2 - 1/32

private def E (x : ℝ) := 5/16*((x^3)^2-1) - 27/32*(x^3-1) + 6291/8960*(x^2-1)

private theorem excess (x : ℝ) (hx : 19/16 ≤ x) :
    3/16*((x^3)^2-351/256) ≤ E x := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  refine le_trans (sq_nonneg (0.08-y)) ?_
  apply sub_nonneg.mp
  unfold E
  ring_nf
  positivity

private theorem pairs (x : ℝ) (hx : 19/16 ≤ x) :
    2.208*(x^3-1)+0.84*(x^3-15/8) ≤ G x - 17/32 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  refine le_trans (sq_nonneg (0.198-4.1*y-3.5*y^2)) ?_
  apply sub_nonneg.mp
  unfold G
  ring_nf
  positivity

private theorem triples (x : ℝ) (hx : 19/16 ≤ x) :
    x^3*(0.144+1.8*(x^3-1)+2.3*(x^3-1.83)) ≤ G x * (2*G x - (x^3)^2) := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  refine le_trans (sq_nonneg (0.41-7.9*y)) ?_
  apply sub_nonneg.mp
  unfold G
  ring_nf
  positivity

private theorem quarter (x : ℝ) (hx : 19/16 ≤ x) : (x^3)^2/4 ≤ G x := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  unfold G
  ring_nf
  positivity

/-- Separated pairs and triples in a layer. The upper pair estimate
comes from two separated centers. The lower estimates are the ball
rearrangements for separation and for the excess over the contact loss. -/
theorem layer_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (W : α × α → ℝ) (hmeas : Measurable W)
    (hs : ∀ y z, W (y,z) = W (z,y)) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1)
    (x e : ℝ) (hx : 19/16 ≤ x) (hm : mass μ = x^3)
    (hg : mass μ ^ 2 - mass μ + 9/16*x^2 - 1/32 ≤ pair μ W)
    (hu : pair μ W ≤ mass μ ^ 2 - 215/256)
    (he : 5/16*(mass μ ^ 2-1) - 27/32*(mass μ-1) + 6291/8960*(x^2-1) ≤ e) :
    3/16*(pair μ W-17/32) ≤ e ∧
    1.104*(mass μ-1) + 0.42*(mass μ-15/8) ≤ (pair μ W-17/32)/2 ∧
    0.30*(mass μ-1) + 23/60*(mass μ-1.83) ≤ triangle μ W/6 - 0.024 := by
  rw [hm] at hg hu he ⊢
  change G x ≤ pair μ W at hg
  change E x ≤ e at he
  refine ⟨?_,?_,?_⟩
  · linarith only [excess x hx,hu,he]
  · linarith only [pairs x hx,hg]
  have hpos : 0 < x^3 := pow_pos (by linarith only [hx]) _
  have hmass : 0 < ∫ _ : α, (1:ℝ) ∂μ := by
    rw [integral_const,smul_eq_mul,mul_one]
    change 0 < mass μ
    exact hpos.trans_eq hm.symm
  have hw := BM.bounded hmeas hr
  have hcs := BM.weighted_square (BM.const 1) (degree_bm μ hw)
    (fun _ => zero_le_one) hmass
  simp only [one_mul,degree_sum μ hw,integral_const,smul_eq_mul,mul_one] at hcs
  change pair μ W ^ 2 / mass μ ≤ wedge μ W at hcs
  rw [hm] at hcs
  have hsq := (div_le_iff₀ hpos).mp hcs
  have hl := (triangle_bounds μ W hmeas hs hr).1
  rw [hm] at hl
  have hmon := mul_nonneg (sub_nonneg.mpr hg)
    (show 0 ≤ 2*pair μ W + 2*G x - (x^3)^2 by linarith only [hg,quarter x hx])
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hsq,hmon,mul_le_mul_of_nonneg_left hl hpos.le,triples x hx]

/-- Splitting the weight w according to final width. The weights s,
t and T use one, at least two, and at least three sites, respectively. -/
theorem layer_recurrence (w s t T : ℕ → ℝ)
    (ht : ∀ j, 2 ≤ j → 0 ≤ t j) (hT : ∀ j, 2 ≤ j → 0 ≤ T j)
    (hsum : ∀ j, 2 ≤ j → w j = s j + t j)
    (h₁ : ∀ j, 3 ≤ j → 7/8*t j + 7/24*T j ≤ s (j+1))
    (h₂ : ∀ j, 3 ≤ j → 1.104*s (j+1) ≤ t (j+2) - T (j+2))
    (h₃ : ∀ j, 2 ≤ j → 0.30*s (j+1) ≤ T (j+3))
    (k : ℕ) :
    7/8*w (k+5) + 1/5*w (k+4) + 7/80*w (k+3) ≤ w (k+6) := by
  rw [hsum _ (by omega),hsum _ (by omega),hsum _ (by omega),hsum _ (by omega)]
  linarith only [h₁ (k+5) (by omega),h₁ (k+4) (by omega),h₁ (k+3) (by omega),
    h₂ (k+4) (by omega),h₃ (k+3) (by omega),h₃ (k+2) (by omega),
    hT (k+4) (by omega),hT (k+3) (by omega),ht (k+4) (by omega)]

end

end VirialSigns
