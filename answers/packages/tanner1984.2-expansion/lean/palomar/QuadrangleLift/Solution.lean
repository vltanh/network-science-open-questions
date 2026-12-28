module

public import QuadrangleLift.Main

public section
open Finset
open QuadrangleLift

namespace QuadrangleLiftChallenge

theorem chart (K : Type) [Field K] [Fintype K] :
    Quadrangle (incidence K) (Fintype.card K) := by
  exact QuadrangleLift.chart K

theorem grid (K : Type) [Field K] [Fintype K] :
    ∃ S : Finset (Label K), S.card = 2 * (Fintype.card K + 1) ∧
      (neighbors (incidence K) S).card ≤ (Fintype.card K + 1) ^ 2 := by
  exact QuadrangleLift.grid K

theorem permutation (h : ℕ) (hh : 0 < h) (A B : Finset (Fin h)) :
    (((univ : Finset (Equiv.Perm (Fin h))).filter fun p => ∀ x ∈ A, p x ∈ B).card : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * ((B.card : ℝ) / h) ^ A.card := by
  exact QuadrangleLift.permutation h hh A B

theorem rectangle (d h : ℕ) (hd : 0 < d) (hh : 0 < h) (S Y : Finset (Port d h)) :
    ((trapped S Y).card : ℝ) ≤ (Fintype.card (Mix d h) : ℝ) *
      ((Y.card : ℝ) / (d * h)) ^ (d * S.card) := by
  exact QuadrangleLift.rectangle d h hd hh S Y

theorem term (n d a b t T : ℕ) (hn : 0 < n) (hab : d = a + b) (ht : t ≤ T)
    (hc : 4 * n * 3 ^ a * (a * T) ^ b ≤ n ^ b) :
    (n.choose t : ℝ) * n.choose (a * t) * (((a * t : ℕ) : ℝ) / n) ^ (d * t) ≤
      (1 / 4 : ℝ) ^ t := by
  exact QuadrangleLift.term n d a b t T hn hab ht hc

theorem existence (d h a b T : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hab : d = a + b) (hT : a * T ≤ d * h)
    (hc : 4 * (d * h) * 3 ^ a * (a * T) ^ b ≤ (d * h) ^ b) :
    ∃ P : Mix d h, Uniform (lift P) d ∧ Above (lift P) T a ∧ Above (flip (lift P)) T a := by
  exact QuadrangleLift.existence d h a b T hd hh hab hT hc

theorem separation :
    ∃ (E : Label (ZMod 17) → Label (ZMod 17) → Prop) (P : Mix 18 290),
      Quadrangle E 17 ∧ Beats E (lift P) 18 36 9 := by
  exact QuadrangleLift.separation

end QuadrangleLiftChallenge
