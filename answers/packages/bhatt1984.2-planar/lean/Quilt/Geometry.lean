module

public import Quilt.Allocation

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Quilt


private lemma sortedRoom {a : Cell} {x y : ℝ}
    (h : room a x y) : room a (max x y) (min x y) := by
  rcases le_total x y with h'|h'
  · rw [max_eq_right h', min_eq_left h']
    exact ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,by rw [mul_comm y];exact h.2.2.2.2⟩
  · rwa [max_eq_left h', min_eq_right h']

private lemma shorter {a : Cell} {x y : ℝ}
    (h : room a x y) : 20000 * (2*a.g+a.p) ≤ y := by
  have hu : (2*a.g+a.p)^2 ≤ 8*area a := by
    linarith [area_lower a, sq_nonneg (2*a.g-a.p), sq_nonneg a.p]
  have hz : 0 ≤ 20000 * (2*a.g+a.p) := by linarith [a.hg,a.hp]
  apply (sq_le_sq₀ hz h.2.1.le).mp
  linarith only [hu, h.2.2.2.2, mul_le_mul_of_nonneg_right h.2.2.1 h.2.1.le,
    area_nonneg a]

private lemma childRoom {a b : Cell} {x y δ u : ℝ}
    (h : room a x y) (hx : y ≤ x) (hd : δ < 1)
    (hu : 1/100 ≤ u) (hu' : u ≤ 99/100)
    (hb : area b ≤ u * ((1-δ)^2 * area a)) :
    room b (u * ((1-δ)*x)) ((1-δ)*y) := by
  have hp : 0 < u := by linarith
  have hp' : 0 < 1 - δ := by linarith
  have hx' := h.1
  have hy' := h.2.1
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.2.2.1 hp'.le,
      mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith)
        (mul_nonneg hp'.le hx'.le)]
  · linarith only [mul_le_mul_of_nonneg_left hx hp'.le,
      mul_le_mul_of_nonneg_right hu (mul_nonneg hp'.le hx'.le)]
  · linarith only [hb, mul_le_mul_of_nonneg_left h.2.2.2.2
      (mul_nonneg hp.le (sq_nonneg (1-δ)))]

/-- Construct a proportional dissection for every finite plan. See `thm:dissect`. -/
theorem dissect {a : Cell} (t : Plan a) (x y : ℝ)
    (h : room a x y) : fits t x y := by
  induction t generalizing x y with
  | stop => exact h
  | cut f l r ihl ihr =>
    obtain ⟨δ,u,hd,hd',hu,hu',hw,hb,hc⟩ := allocation f
    have hs := sortedRoom h
    have hx : min x y ≤ max x y := (min_le_left x y).trans (le_max_left x y)
    refine ⟨h, δ, u, hd, hd', by linarith, by linarith, ?_, ?_, ?_⟩
    · linarith only [hw,mul_le_mul_of_nonneg_left (shorter hs) hd]
    · exact ihl _ _ (childRoom hs hx hd' hu hu' hb)
    · exact ihr _ _ (childRoom hs hx hd' (by linarith) (by linarith) hc)

end Quilt
