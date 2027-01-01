module

public import Broom.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Broom

variable {V : Type} [Fintype V]

/-- Bounds for the first layer and for the deeper vertices with a subadditive cost.
See `lem:costs`. -/
theorem costs (x : ℝ) (r h c : ℕ → ℝ) (H : Profile x r h)
    (hr : Antitone (fun i => gain r (i+1) - gain r i))
    (hc : SubAdd c) (hz : c 0 = 0) (he : ∀ i, c i ≤ tail r h i)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    (k * r 1 + gain r m) * p ≤ a ∧ c m * p ≤ s := by
  have hg := merge (gain r) (by simp [gain]) hr
  induction F with
  | nil => simp [hz, gain]
  | @cons p y a b s t i j k m hp hy e branch _ _ J =>
    have I := tree x r h H y b t i j branch
    have B : r (i+j+1) * p ≤ y := by
      have a' : p ≤ (x-r (i+j))*y := by linarith [I.1]
      have z := mul_le_mul_of_nonneg_left a' (H.rp (i+j+1))
      rwa [← mul_assoc, H.step, one_mul] at z
    constructor
    · push_cast
      have E := mul_le_mul_of_nonneg_right (hg (i+j) m) hp
      unfold gain at *
      linarith [J.1]
    · have D := mul_le_mul_of_nonneg_right (he (i+j)) hp
      unfold tail at D
      linarith [mul_le_mul_of_nonneg_right (hc (i+j) m) hp,
        mul_le_mul_of_nonneg_right B (H.hp (i+j)), I.2, J.2]

end Broom
