module

public import CliquePacking.Comparison

public section
open Finset Filter
open CliquePacking
open scoped Classical

namespace CliquePackingChallenge

theorem residual (d θ K q w : ℝ) (hd : 0 < d) (hθ : 0 < θ)
    (hq : 1 ≤ q) (hw : 0 ≤ w)
    (he : (2*q-d*θ)^2 + 2*w ≤ K*d) (hs : 16*Real.exp 4*K ≤ d*θ^2) :
    2*Real.exp 4*w ≤ budget q := by
  exact CliquePacking.residual d θ K q w hd hθ hq hw he hs

theorem clip {T : Type} (s : Finset T) (u v : T → ℝ) (i : T) (hi : i ∈ s)
    (h : ∀ j ∈ s, 0 ≤ u j ∧ u j ≤ v j) (h₂ : 2*u i ≤ v i) :
    (∏ j ∈ s, v j) ≤ 2*((∏ j ∈ s, v j) - ∏ j ∈ s, u j) := by
  exact CliquePacking.clip s u v i hi h h₂

theorem packing {Ω C : Type} [Fintype Ω] (B : Finset C)
    (H : C → Ω → Prop) [∀ i, DecidablePred (H i)]
    (g f : Ω → ℝ) (L : ℝ) (h : ∀ x, f x ≤ g x)
    (hd : ∀ i ∈ B, ∀ j ∈ B, ∀ x, H i x → H j x → i = j)
    (hb : ∀ i ∈ B, L ≤ ∑ x, if H i x then 2*(g x-f x) else 0) :
    (∑ x, f x) + B.card * L/2 ≤ ∑ x, g x := by
  exact CliquePacking.packing B H g f L h hd hb

theorem shift (θ c d t : ℝ) (hθ : 0 < θ) (hd : 0 < d) :
    d * Real.exp (θ*(t-c^2*Real.log d)) =
      Real.exp (θ*(t-(c^2-1/θ)*Real.log d)) := by
  exact CliquePacking.shift θ c d t hθ hd

theorem band (θ c α K C : ℝ) (hθ : 0 < θ) (hC : 0 < C)
    (hl : c^2-1/θ < α) (hu : α < c^2)
    (d t w : ℕ → ℝ) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (ht : ∀ᶠ i in Filter.atTop, |t i-α*Real.log (d i)| ≤ K)
    (hw : ∀ᶠ i in Filter.atTop, C*d i * Real.exp (θ*(t i-c^2*Real.log (d i))) ≤ w i) :
    Filter.Tendsto (fun i => t i-c^2*Real.log (d i)) Filter.atTop Filter.atBot ∧
      Filter.Tendsto w Filter.atTop Filter.atTop := by
  exact CliquePacking.band θ c α K C hθ hC hl hu d t w hd ht hw

end CliquePackingChallenge
