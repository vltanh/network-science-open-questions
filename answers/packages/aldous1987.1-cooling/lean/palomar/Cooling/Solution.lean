module

public import Cooling.Schedule

public section
open Finset
open Cooling
open scoped Classical

namespace CoolingChallenge

theorem metropolis {V : Type} (h : V → ℝ) (x y : V) (β γ H : ℝ)
    (cool : β ≤ γ) (cap : h x ≤ H) :
    mass β H h x ≤ mass γ H h x ∧
    mass β H h x * accept β h x y = mass β H h y * accept β h y x := by
  exact Cooling.metropolis h x y β γ H cool cap

theorem layers {V : Type} [Fintype V] {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    stay w K f ≤ (1-a) * mean w f := by
  exact Cooling.layers h f hf

theorem rayleigh {V : Type} [Fintype V] {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) :
    |form w K f f| ≤ rate a * sq w f := by
  exact Cooling.rayleigh h f

theorem contraction {V : Type} [Fintype V] {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) :
    sq w (act K f) ≤ (rate a)^2 * sq w f := by
  exact Cooling.contraction h f

theorem survival {V : Type} [Fintype V] {A : V → Prop} {w z : V → ℝ}
    {ss : List (Step V)} (g : Growing A w ss z) :
    sq w (alive A ss) ≤ gain ss * (∑ x, z x) := by
  exact Cooling.survival g

theorem obstruction {V : Type} [Fintype V] {A : V → Prop} {w z : V → ℝ}
    {ss : List (Step V)} (g : Growing A w ss z) :
    mean w (fun x => 1 - alive A ss x) ≤ escape A ss := by
  exact Cooling.obstruction g

theorem leakage {V : Type} [Fintype V] {U T : V → Prop} {ss : List (Step V)}
    (c : ∀ s ∈ ss, Control U T s) (nest : ∀ x, T x → U x)
    (f : V → ℝ) (b : ℝ) (hb : 0 ≤ b) (hf : ∀ x, f x ≤ 1) (ht : ∀ x, T x → f x ≤ b)
    (x : V) (hx : U x) :
    run ss f x ≤ bit (band U T) x * alive (band U T) ss x + leaks ss + b := by
  exact Cooling.leakage c nest f b hb hf ht x hx

theorem cooling {V : Type} [Fintype V] {U G : V → Prop} {ss : List (Step V)} {b : ℝ}
    (c : Schedule U G ss b) (x : V) (hx : U x) :
    run ss (fun y => 1 - bit G y) x ≤ b := by
  exact Cooling.cooling c x hx

end CoolingChallenge
