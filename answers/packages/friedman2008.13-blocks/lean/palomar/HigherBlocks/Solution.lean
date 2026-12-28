module

public import HigherBlocks.Main

public section
open Finset
open scoped Classical
open HigherBlocks

namespace HigherBlocksChallenge

theorem support {V : Type} [Fintype V] (p x : V → ℝ) (hp : probability p) :
    av p (up x) ^ 2 ≤ mass p x * en p (up x) := by
  exact HigherBlocks.support p x hp

theorem ellipse (a b u v z β : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ β)
    (hz : (z-a*b)^2 ≤ β^2 * u * v) :
    z^2 ≤ (a^2 + β*u) * (b^2 + β*v) := by
  exact HigherBlocks.ellipse a b u v z β hu hv hb hz

theorem mixingBound {V : Type} [Fintype V] (p : V → ℝ) (T : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (x y : V → ℝ) :
    (form p T (up y) (up x))^2 ≤
      (cap p β y * en p (up y)) * (cap p β x * en p (up x)) := by
  exact HigherBlocks.mixingBound p T β hp hb hu hm x y

theorem phase {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β r : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (hr : 0 ≤ r)
    (x y : V → ℝ) (he : ∀ i, r * y i = act C x i) :
    r^2 * en p (up y) ≤ cap p β y * cap p β x * en p (up x) := by
  exact HigherBlocks.phase p T C β r hp hb hu hm hc hr x y he

theorem splitCap {V : Type} [Fintype V] (p x : V → ℝ) (β : ℝ)
    (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1) :
    cap p β x * cap p β (-x) ≤ ((1+β)/2)^2 := by
  exact HigherBlocks.splitCap p x β hp hb hu

theorem separation {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β r : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (hr : 0 ≤ r)
    (x y : V → ℝ) (he : ∀ i, r * y i = act C x i)
    (hy : 0 < balance p y) (hx : balance p x ≤ balance p y) :
    r ≤ (1+β)/2 := by
  exact HigherBlocks.separation p T C β r hp hb hu hm hc hr x y he hy hx

theorem complexMode {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (μ : ℂ) (z : V → ℂ)
    (he : ∀ i, (∑ j, (C i j : ℂ) * z j) = μ * z i)
    (hz : ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < balance p (fun i => (w * z i).re)) :
    ‖μ‖ ≤ (1+β)/2 := by
  exact HigherBlocks.complexMode p T C β hp hb hu hm hc μ z he hz

theorem compression {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hc : below C T) (x y : V → ℝ)
    (hm : |form p T x y| ≤ β)
    (hn : form p T (fun i => |x i|) (fun i => |y i|) ≤ 1) :
    |form p C x y| ≤ (1+β)/2 := by
  exact HigherBlocks.compression p T C β hp hc x y hm hn

theorem survival (a b : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hu : t^2 ≤ 1/256)
    (ha : a 0 = 1) (hb : b 0 = 0)
    (hc : ∀ j, (1-t^2)*a j - t*b j ≤ a (j+1))
    (hd : ∀ j, b (j+1) ≤ t*a j + 3/4*b j) (k : ℕ) :
    (1-6*t^2)^k ≤ a k ∧ b k ≤ 5*t*a k := by
  exact HigherBlocks.survival a b t ht hu ha hb hc hd k

theorem perron (m : ℕ) (ρ δ : ℝ) (hm : 0 < m) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hd : 0 ≤ δ) (he : (m:ℝ)*δ ≤ 1/256) (hb : 1-6*m*δ ≤ ρ^m) :
    19/20 ≤ ρ^m ∧ 1-ρ ≤ 7*δ := by
  exact HigherBlocks.perron m ρ δ hm hr hu hd he hb

theorem iterate (x : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hx : ∀ i, x (i+1) ≤ 3/4*x i + b) (j : ℕ) :
    x j ≤ (3/4)^j * x 0 + 4*b := by
  exact HigherBlocks.iterate x b hb hx j

theorem firstVisit (x : ℕ → ℝ) (t v δ ρ h : ℝ) (j k : ℕ)
    (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hp : 1-ρ ≤ 7*δ)
    (h0 : x 0 ≤ v) (hx : ∀ i, x (i+1) ≤ 3/4*x i + t*δ)
    (hc : |ρ^k * (1-ρ) - h| ≤ 5*t*x j) :
    |1-ρ-h| ≤ 5*t*v*(3/4)^j + 20*t^2*δ + 49*k*δ^2 := by
  exact HigherBlocks.firstVisit x t v δ ρ h j k ht hd hr hu hp h0 hx hc

end HigherBlocksChallenge
