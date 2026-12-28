module

public import FiniteCheeger.Coarea

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

private theorem halfEdge {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : (1 + c)^2 = 1 + t^2) (x y : ℝ) :
    t * (x^2 - y^2) ≤ (x-y)^2 + c * (x^2 + y^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + c + t by positivity)
  linarith only [congrArg (fun z => z*x^2) he, sq_nonneg (x - (1+c+t)*y)]

/-- The sharp comparison on one edge, `lem:edge`. -/
theorem edgeBound {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : (1 + c)^2 = 1 + t^2) (x y : ℝ) :
    t * |x^2 - y^2| ≤ (x-y)^2 + c * (x^2 + y^2) := by
  rcases le_total (x^2) (y^2) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [halfEdge ht hc he y x]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact halfEdge ht hc he x y

/-- A supporting line for the killed energy, `thm:tangent`. -/
theorem tangent {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {h b t c : ℝ}
    (hex : G.expands h) (hb : G.budget b) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : (1+c)^2 = 1 + t^2) (hk : t ≤ 1 + b*c) (f : V → ℝ) :
    (t*h-c) * G.vol (fun x => (f x)^2) ≤ G.energy f := by
  let g := fun i => (f i)^2
  have hg : ∀ i, 0 ≤ g i := fun i => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (coarea hex g hg) ht
  have h2 := mul_le_mul_of_nonneg_left (hb g hg) hc
  have h3 : t * G.flow g ≤ G.energy f + c *
      ((∑ e, G.weight e * (g (G.left e) + g (G.right e))) +
        b * (∑ x, G.loss x * g x)) := by
    have he' : t * ∑ e, G.weight e * |g (G.left e) - g (G.right e)| ≤
        (∑ e, G.weight e * (f (G.left e) - f (G.right e))^2) +
        c * ∑ e, G.weight e * (g (G.left e) + g (G.right e)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro e _
      have h := edgeBound ht hc he (f (G.left e)) (f (G.right e))
      unfold g
      linarith only [mul_le_mul_of_nonneg_left h (G.weightNonneg e)]
    have hn : 0 ≤ ∑ x, G.loss x * g x := sum_nonneg fun x _ =>
      mul_nonneg (G.lossNonneg x) (hg x)
    unfold Network.flow Network.energy
    change _ ≤ (_ + ∑ x, G.loss x * g x) + _
    linarith only [he', mul_le_mul_of_nonneg_right hk hn]
  change _ * G.vol g ≤ _
  linarith only [h1,h2,h3]

end FiniteCheeger
