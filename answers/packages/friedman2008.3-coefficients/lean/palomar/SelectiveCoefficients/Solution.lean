module

public import SelectiveCoefficients.Main

public section
open Finset Filter
open scoped Classical Topology
open SelectiveCoefficients

namespace SelectiveCoefficientsChallenge

theorem geometricBinomial (b η : ℝ) (hb : 1 ≤ b) (he : 0 < η)
    (N h j : ℕ) (hj : N ≤ j) :
    b^N * η^h * (j.choose h : ℝ) ≤ (b*(1+η))^j := by
  exact SelectiveCoefficients.geometricBinomial b η hb he N h j hj

theorem certificate (a : ℕ → ℝ) (b η M : ℝ) (hb : 1 ≤ b) (he : 0 < η)
    (ha : majorant a (b*(1+η)) M) (N h : ℕ) :
    |moment a h - ∑ j ∈ range N, a j * (j.choose h : ℝ)| ≤ M / (b^N * η^h) := by
  exact SelectiveCoefficients.certificate a b η M hb he ha N h

theorem averageZero (w : ℕ → ℕ → ℝ) (P : Polynomial ℝ) (hw : weights w)
    (h : Tendsto (average w P) atTop (𝓝 0)) : P = 0 := by
  exact SelectiveCoefficients.averageZero w P hw h

theorem cancellation (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (p : ℕ) (hw : weights w) (hx : ∀ k, 0 < x k)
    (hd : ∀ i < p, ∀ j : ℕ, 0 < j →
      Tendsto (fun k => average w (P i) k * (x k)^j) atTop (𝓝 0))
    (he : ∀ i < p, Tendsto (fun k => expansion w x P p k / (x k)^i) atTop (𝓝 0)) :
    ∀ i < p, P i = 0 := by
  exact SelectiveCoefficients.cancellation w x P p hw hx hd he

theorem localIncidences (d m c : ℕ) (hm : m ≤ d) (hp : m = d → Even d)
    (hd : 3 ≤ d ∨ c = 1) (h0 : 1 ≤ d) : m + 4 ≤ 2*d + 2*c := by
  exact SelectiveCoefficients.localIncidences d m c hm hp hd h0

theorem singles {V : Type} (s : Finset V) (d m c : V → ℕ) (h a : ℕ)
    (h0 : ∀ v ∈ s, 1 ≤ d v) (hm : ∀ v ∈ s, m v ≤ d v)
    (hp : ∀ v ∈ s, m v = d v → Even (d v))
    (hd : ∀ v ∈ s, 3 ≤ d v ∨ c v = 1)
    (hc : ∑ v ∈ s, c v ≤ 2)
    (hg : (∑ v ∈ s, d v) + 2 = 2*h + 2*s.card)
    (ha : ∑ v ∈ s, m v = 2*a) : a ≤ 2*h := by
  exact SelectiveCoefficients.singles s d m c h a h0 hm hp hd hc hg ha

theorem poleOrder (i r t τ h a m p : ℕ) (ht : τ ≤ t) (hr : t + h = r)
    (ha : a ≤ 2*h) (hm : m + 2*r ≤ 2*i) (hp : p ≤ a + m)
    (hs : 0 < p → 0 < a) :
    p + 2*τ ≤ 2*i ∧ (0 < p → τ < i) ∧
      (i = τ + 1 → 0 < p → r = i ∧ t = τ ∧ h = 1 ∧ m = 0 ∧ p ≤ 2) := by
  exact SelectiveCoefficients.poleOrder i r t τ h a m p ht hr ha hm hp hs

theorem attachments (q : ℝ) (hq : 1 < q) :
    bridge q = 1/(q*(q-1)) ∧ tails q = (q+1)/q := by
  exact SelectiveCoefficients.attachments q hq

theorem portProduct (q a b c : ℝ) (hq : 1 < q) :
    port q a b c = a*b/q^2 := by
  exact SelectiveCoefficients.portProduct q a b c hq

theorem loss {I : Type} (s : Finset I) (q : ℝ) (a b c w : I → ℝ) (hq : 1 < q)
    (hw : ∀ i ∈ s, 0 ≤ w i * (a i * b i))
    (hp : ∃ i ∈ s, 0 < w i * (a i * b i)) :
    (∑ i ∈ s, w i * port q (a i) (b i) (c i)) =
      (∑ i ∈ s, w i * (a i * b i)) / q^2 ∧
    0 < ∑ i ∈ s, w i * port q (a i) (b i) (c i) := by
  exact SelectiveCoefficients.loss s q a b c w hq hw hp

end SelectiveCoefficientsChallenge
