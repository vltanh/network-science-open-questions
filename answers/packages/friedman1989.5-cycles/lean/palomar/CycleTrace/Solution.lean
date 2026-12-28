module

public import CycleTrace.Main

public section
open Finset Filter Topology
open scoped Classical
open CycleTrace

namespace CycleTraceChallenge

theorem comparison {E : Type} [Fintype E] [Nonempty E] (N : E → Finset E)
    (f w : E → ℝ) (a b : ℝ) (hf : ∀ e, 0 < f e) (hw : ∀ e, 0 < w e)
    (he : ∀ e, ∑ j ∈ N e, f j = a * f e)
    (hu : ∀ e, ∑ j ∈ N e, w j ≤ b * w e) : a ≤ b := by
  exact CycleTrace.comparison N f w a b hf hw he hu

theorem degreeBound {E : Type} [Fintype E] [Nonempty E] (N : E → Finset E)
    (f : E → ℝ) (a : ℝ) (i : ℕ) (hf : ∀ e, 0 < f e)
    (he : ∀ e, ∑ j ∈ N e, f j = a * f e)
    (hp : ∀ e, 0 < (N e).card)
    (hs : ∀ e, ∀ j ∈ N e, (N e).card + (N j).card ≤ 2*i+2) :
    a ≤ (i : ℝ)+1 := by
  exact CycleTrace.degreeBound N f a i hf he hp hs

theorem powerTail (q u B : ℝ) (h b : ℕ) (f : ℕ → ℝ) (hu : 0 < u)
    (hq : u < q) (hb : 0 ≤ B)
    (hf : ∀ l : ℕ, |f l| ≤ B * (l+1 : ℝ)^h * u^l) :
    Summable (fun l : ℕ => f l / q^l) ∧
      ∃ C : ℝ, ∀ k : ℕ, ∀ p : ℕ → ℝ, (∀ l : ℕ, |p l| ≤ (l+1 : ℝ)^b) →
        Summable (fun l : ℕ => f (k+l) * p l / q^l) ∧
        |∑' l : ℕ, f (k+l) * p l / q^l| ≤ C * (k+1 : ℝ)^h * u^k := by
  exact CycleTrace.powerTail q u B h b f hu hq hb hf

theorem radial (q t : ℝ) (hq : 0 < q) (ht : 0 < t) (hle : t ≤ q)
    (F : ℕ → ℕ → ℝ) (h0 : ∀ j, F 0 j = (t/q)^j)
    (hz : ∀ l, F (l+1) 0 = (q+1) * F l 1)
    (hs : ∀ l j, F (l+1) (j+1) = F l j + q * F l (j+2)) :
    ∀ l j, F l j ≤ (t+q/t)^l * (t/q)^j := by
  exact CycleTrace.radial q t hq ht hle F h0 hz hs

theorem mesh (N : ℕ) (L M : ℝ) (f : ℝ → ℝ) (hN : 0 < N) (hL : 0 ≤ L)
    (hc : 2*L ≤ (N : ℝ)^2) (h0 : |f 0| ≤ 1)
    (hg : ∀ n ≥ N, |f (1/(n:ℝ))| ≤ 1)
    (hl : ∀ x ∈ Set.Icc 0 (1/(N:ℝ)), ∀ y ∈ Set.Icc 0 (1/(N:ℝ)),
      |f x - f y| ≤ L * M * |x-y|)
    (hm : ∃ x ∈ Set.Icc 0 (1/(N:ℝ)), M = |f x|) : M ≤ 2 := by
  exact CycleTrace.mesh N L M f hN hL hc h0 hg hl hm

theorem projection {V E : Type} (star : V → Finset E) (head : E → V)
    (rev : E → E) (f : E → ℝ) (F : V → ℝ) (t : ℝ) (v : V) (ht : 1 < t)
    (hi : ∀ e, rev (rev e) = e) (hv : ∀ e ∈ star v, head (rev e) = v)
    (hs : ∑ e ∈ star v, f e = F v)
    (he : ∀ e, t * f e = F (head e) - f (rev e)) :
    ∑ e ∈ star v, F (head e) = (t + ((star v).card - (1:ℝ))/t) * F v := by
  exact CycleTrace.projection star head rev f F t v ht hi hv hs he

theorem push {I : Type} (s : Finset I) (u v : I → ℝ) (a b : ℝ)
    (hx : ∑ i ∈ s, (u i)^2 ≤ a) (hy : ∑ i ∈ s, (v i)^2 ≤ b) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt a * Real.sqrt b := by
  exact CycleTrace.push s u v a b hx hy

theorem geometric (a b n v : ℝ) (i k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) (h1 : n * a^k ≤ v) (h2 : b^k ≤ n^i * v) :
    (a^i * b)^k ≤ v^(i+1) := by
  exact CycleTrace.geometric a b n v i k ha hb hn h1 h2

theorem balance (a b w : ℝ) (i k : ℕ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : 0 < w) (h : a^i * b ≤ w^(i+1)) :
    b^k ≤ ((w/a)^k)^i * w^k := by
  exact CycleTrace.balance a b w i k ha hb hw h

theorem isolate (r : ℕ) (I : Finset ℕ) (i : ℕ) (X : ℕ → ℝ) (B : ℝ)
    (hi : i ∈ I) (hr : ∀ j ∈ I, j ≤ r) (hB : 0 ≤ B)
    (hx : ∀ a : ℕ, 0 < a → a ≤ 2^I.card →
      |∑ j ∈ I, X j * (a : ℝ)^(r-j)| ≤ B) :
    |X i| ≤ (1+2^r : ℝ)^I.card * B := by
  exact CycleTrace.isolate r I i X B hi hr hB hx

theorem integerSample (r q k : ℕ) (s : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hs : 0 < s) (he : s^2 = (q : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (q : ℝ)^k ≤ (m : ℝ)^(2*r) ∧
      (m : ℝ)^r * s^k ≤ 2^r * (q : ℝ)^k := by
  exact CycleTrace.integerSample r q k s hr hq hs he

theorem sampling (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (he : s^2 = (q : ℝ)) (hc : 0 ≤ C)
    (hT : Expansion r q T A C h) (hF : Fits r q s T) :
    ∃ (B : ℝ) (H : ℕ), 0 ≤ B ∧ ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k|^(2*r) ≤ B * (k : ℝ)^H * ((q : ℝ)^(r+i))^k := by
  exact CycleTrace.sampling r q s C h T A hr hq hs he hc hT hF

theorem absorb (r q i n k : ℕ) (b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) ≤ (q : ℝ)^(r+i)) :
    b^k * (n : ℝ)^(r-i) ≤ (q : ℝ)^k + (n : ℝ)^r * s^k := by
  exact CycleTrace.absorb r q i n k b s hr hi hb hs hq h

theorem criterion (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (he : s^2 = (q : ℝ)) (hc : 0 ≤ C) (hT : Expansion r q T A C h)
    (hb : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k| ≤ C * (k : ℝ)^h * (max s (μ i))^k)
    (hd : Detects r q A μ) :
    Fits r q s T ↔ Test r q μ := by
  exact CycleTrace.criterion r q s C h T A μ hr hq hs he hc hT hb hd

theorem obstruction (d : ℕ) (hd : 93 ≤ d) :
    ∃ i : ℕ, i+2 ≤ d ∧ (2*d-1)^(d+1+i) < (i+1)^(2*(d+1)) := by
  exact CycleTrace.obstruction d hd

theorem threshold (d : ℕ) (μ : ℕ → ℝ) (hd : 2 ≤ d)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∀ i, μ i ≤ (i : ℝ)+1)
    (hl : ∀ i, i+2 ≤ d → (i : ℝ)+1 ≤ μ i)
    (h2 : d = 2 → μ 2 ^ 2 ≤ 6) :
    Test (d+1) (2*d-1) μ ↔ d ≤ 92 := by
  exact CycleTrace.threshold d μ hd hn hu hl h2

theorem cutoff (d : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (hd : 2 ≤ d) (hs : 0 < s) (he : s^2 = ((2*d-1 : ℕ) : ℝ))
    (hc : 0 ≤ C) (hT : Expansion (d+1) (2*d-1) T A C h)
    (hb : ∀ i < d+1, ∀ k : ℕ, 0 < k →
      |A i k| ≤ C * (k : ℝ)^h * (max s (μ i))^k)
    (hdet : Detects (d+1) (2*d-1) A μ)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∀ i, μ i ≤ (i : ℝ)+1)
    (hl : ∀ i, i+2 ≤ d → (i : ℝ)+1 ≤ μ i)
    (h2 : d = 2 → μ 2 ^ 2 ≤ 6) :
    Fits (d+1) (2*d-1) s T ↔ d ≤ 92 := by
  exact CycleTrace.cutoff d s C h T A μ hd hs he hc hT hb hdet hn hu hl h2

end CycleTraceChallenge
