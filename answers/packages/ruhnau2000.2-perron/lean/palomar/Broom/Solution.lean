module

public import Broom.Slope

public section
open Finset
open Broom
open scoped Classical

namespace BroomChallenge

theorem tree (x : ℝ) (r h : ℕ → ℝ) (H : Profile x r h)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    r (k+m) * p ≤ a ∧ h (k+m) * p ≤ a+s := by
  exact Broom.tree x r h H p a s k m F

theorem merge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : Antitone (fun i => f (i+1) - f i)) : SubAdd f := by
  exact Broom.merge f hz hd

theorem costs (x : ℝ) (r h c : ℕ → ℝ) (H : Profile x r h)
    (hr : Antitone (fun i => gain r (i+1) - gain r i))
    (hc : SubAdd c) (hz : c 0 = 0) (he : ∀ i, c i ≤ tail r h i)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    (k * r 1 + gain r m) * p ≤ a ∧ c m * p ≤ s := by
  exact Broom.costs x r h c H hr hc hz he p a s k m F

theorem slope (q z l v : ℝ) (hq : 0 < q) (hu : q ≤ 51/100)
    (hz : 0 < z) (hb : z ≤ q^2) (hl : 3 ≤ l)
    (hroot : 2*q-1 ≤ z^2*q^2)
    (hv : l*z*q^2 - (2*q-1)/(1-q)^2 ≤ (1-q^2)*v) : 0 < v := by
  exact Broom.slope q z l v hq hu hz hb hl hroot hv

theorem limitCost (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    1 + (q + 1/q) + q^2/(1-q) = 4 + (2*q-1)^2/(q*(1-q)) := by
  exact Broom.limitCost q hq hu

end BroomChallenge
