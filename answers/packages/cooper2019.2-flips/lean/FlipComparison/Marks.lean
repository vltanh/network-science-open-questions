module

public import FlipComparison.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FlipComparison

private theorem fibres {I X : Type} [Fintype I] [Fintype X] (p : I → X) (g : X → ℝ) :
    (∑ i, g (p i)) = ∑ x, ((over p x).card : ℝ) * g x := by
  rw [← sum_fiberwise_of_maps_to' (g := p) (t := univ) (fun i _ => mem_univ _) g]
  simp only [over, sum_const, nsmul_eq_mul]

private theorem ceiling {I X : Type} [Fintype I] [Fintype X] (p : I → X) (g : X → ℝ)
    (D : ℝ) (h : ∀ x, ((over p x).card : ℝ) ≤ D) :
    (∑ i, g (p i)^2) ≤ D * (∑ x, g x ^ 2) := by
  rw [fibres p (fun x => g x ^ 2), mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

private theorem scatter {E : Type} [Fintype E] (f : E → ℝ) (c : ℝ) :
    (∑ e, ∑ j, (f e - f j)^2) ≤
      4 * (Fintype.card E : ℝ) * ∑ e, (f e - c)^2 := by
  have hs (e j : E) : (f e - f j)^2 ≤ 2*(f e - c)^2 + 2*(f j - c)^2 := by
    nlinarith [sq_nonneg (f e + f j - 2*c)]
  apply (sum_le_sum (fun e _ => sum_le_sum (fun j _ => hs e j))).trans
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
  exact le_of_eq (by ring)

/-- Line graph estimate in terms of the vertex Poincaré constant, `lem:line`. -/
theorem line {E V : Type} [Fintype E] [Fintype V] (a : Arcs E V)
    (g : V → ℝ) (c m d t : ℝ) (hm : 0 < m) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hg : ∀ e, (∑ j ∈ over a.tail (a.tail e), (a.val j - g (a.tail e))) = 0)
    (hlo : ∀ e, m ≤ ((over a.tail (a.tail e)).card : ℝ))
    (hhi : ∀ v, ((over a.tail v).card : ℝ) ≤ d)
    (hp : (∑ v, (g v - c)^2) ≤
      t * ∑ e, (g (a.tail e) - g (a.tail (a.rev e)))^2) :
    m * (∑ e, ∑ j, (a.val e - a.val j)^2) ≤
      4 * (Fintype.card E : ℝ) * (2 + 8*d*t) * starCost a := by
  let V₀ := ∑ e, (a.val e - g (a.tail e)) ^ 2
  have hs : m * V₀ ≤ starCost a := by
    unfold V₀ starCost
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    let z := g (a.tail e)
    let A := over a.tail (a.tail e)
    have hi (j : E) : (a.val e - z)^2 - 2*(a.val e - z)*(a.val j - z) ≤
        (a.val e - a.val j)^2 := by nlinarith [sq_nonneg (a.val j - z)]
    have ht := sum_le_sum (s := A) (fun j _ => hi j)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, show
      (∑ j ∈ A, (a.val j-z)) = 0 from hg e, mul_zero, sub_zero] at ht
    exact (mul_le_mul_of_nonneg_right (hlo e) (sq_nonneg _)).trans ht
  have hv : (∑ e, (a.val e - g (a.tail (a.rev e)))^2) = V₀ := by
    exact sum_bijective _ a.inv.bijective (fun e => by simp)
      (fun e _ => by rw [a.symm])
  have hh : (∑ e, (g (a.tail e) - g (a.tail (a.rev e)))^2) ≤ 4*V₀ := by
    have hi (e : E) : (g (a.tail e) - g (a.tail (a.rev e)))^2 ≤
        2 * (a.val e - g (a.tail e))^2 + 2 * (a.val e - g (a.tail (a.rev e)))^2 := by
      nlinarith [sq_nonneg (2*a.val e - g (a.tail e) - g (a.tail (a.rev e)))]
    have hz := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv] at hz
    unfold V₀ at *
    linarith
  have hm₀ : (∑ e, (g (a.tail e) - c)^2) ≤ d * (t * (4*V₀)) :=
    (ceiling a.tail (fun v => g v - c) d hhi).trans
      (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hh ht)) hd)
  have ha : (∑ e, (a.val e - c)^2) ≤ (2 + 8*d*t)*V₀ := by
    have hi (e : E) : (a.val e - c)^2 ≤
        2 * (a.val e - g (a.tail e))^2 + 2 * (g (a.tail e) - c)^2 := by
      nlinarith [sq_nonneg (a.val e + c - 2*g (a.tail e))]
    have hz := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hz
    unfold V₀ at *
    linarith
  calc
    _ ≤ m * (4 * (Fintype.card E : ℝ) * ((2 + 8*d*t)*V₀)) :=
      mul_le_mul_of_nonneg_left ((scatter a.val c).trans
        (mul_le_mul_of_nonneg_left ha (by positivity))) hm.le
    _ = 4 * (Fintype.card E : ℝ) * (2 + 8*d*t) * (m * V₀) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

private theorem symmetric {V : Type} (a b : V) : edge a b = edge b a := by
  funext x y
  simp only [edge]
  congr 1
  apply propext
  tauto

/-- A change of marked edge at a common vertex, `lem:adjacent`. -/
theorem adjacent {V : Type} (H : V → V → ℝ) (p b q r : V)
    (h1 : p ≠ b) (h2 : p ≠ q) (h3 : p ≠ r) (h4 : b ≠ q) (h5 : b ≠ r) (h6 : q ≠ r)
    (hp : H p b = 0) (hq : H b q = 0) (hr : H b r = 0)
    (hpq : H p q = 1) (hqr : H q r = 1) :
    Legal (mark H b p q) p b q r ∧ swap (mark H b p q) p b q r = mark H b q r := by
  refine ⟨⟨h1,h2,h3,h4,h5,h6,?_⟩, ?_⟩
  · simp [mark, edge, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h4.symm,
      hp,hq,hr,hpq,hqr]
  · unfold swap mark
    rw [symmetric p b]
    abel

/-- Commutation of a switch and a marking as signed edits, `lem:square`. -/
theorem square {V : Type} (H : V → V → ℝ) (a b c w x y : V) :
    swap (mark H b x y) a b c w = mark (swap H a b c w) b x y := by
  unfold swap mark
  abel

/-- Comparison with a marked family of routes, `thm:marked`. -/
theorem marked {M S B F : Type} [Fintype M] [Fintype S] [Fintype B] [Fintype F]
    (s : M → S) (l r : M → B) (j : M → F) (x : S → ℝ) (y : B → ℝ) (z : F → ℝ)
    (A C D K : ℝ) (hc : 0 ≤ C)
    (hs : ∀ i, A ≤ ((over s i).card : ℝ))
    (hl : ∀ i, ((over l i).card : ℝ) ≤ C)
    (hr : ∀ i, ((over r i).card : ℝ) ≤ C)
    (hj : ∀ i, ((over j i).card : ℝ) ≤ D)
    (hw : ∀ i, x (s i) = y (l i) + z (j i) + y (r i))
    (hy : sumSquares y ≤ K * sumSquares z) :
    A * sumSquares x ≤ 3 * (2*C*K + D) * sumSquares z := by
  have hl₀ := ceiling l y C hl
  have hr₀ := ceiling r y C hr
  have hj₀ := ceiling j z D hj
  have hs₀ : A * sumSquares x ≤ ∑ i, x (s i)^2 := by
    unfold sumSquares
    rw [fibres s (fun i => x i ^ 2), mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
  have hi (i : M) : x (s i)^2 ≤ 3 * (y (l i)^2 + z (j i)^2 + y (r i)^2) := by
    rw [hw]
    nlinarith [sq_nonneg (y (l i) - z (j i)), sq_nonneg (z (j i) - y (r i)),
      sq_nonneg (y (r i) - y (l i))]
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hh
  unfold sumSquares at *
  linarith [mul_le_mul_of_nonneg_left hy hc]

end FlipComparison
