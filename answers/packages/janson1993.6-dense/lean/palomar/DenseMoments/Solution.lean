module

public import DenseMoments.Probability

public section
open Finset Function Filter Topology MeasureTheory
open DenseMoments
open scoped Classical

namespace DenseMomentsChallenge

theorem centers (c q : ℝ) (hc : c ≠ 0) :
    edges c q = c/2 - 1 + trees c q + vertices c q ∧
    c/2 - 1 + trees c q = ((c-1)^2 - (1-q)^2)/(2*c) ∧
    2*(c/2 - 1 + trees c q) - vertices c q =
      (3*(c-1)^2-3*(1-q)^2-(1-q)*(c-q)^2)/(2*c) := by
  exact DenseMoments.centers c q hc

theorem pendant (d h : ℕ) (hh : h ≤ d) (z : ℝ) :
    ∑ k ∈ range (h+1), (h.choose k : ℝ) * (1-z)^k * z^(d-k) = z^(d-h) := by
  exact DenseMoments.pendant d h hh z

theorem deficit (c n d s : ℝ) (hc : 1 ≤ c) (hn : 0 < n)
    (hs : 0 ≤ s) (hd : s ≤ d) (hu : 2*d ≤ n) :
    -(2*c*d^2/n) ≤ (c*n-2*s)*Real.log (1-d/n) + c*d ∧
    (c*n-2*s)*Real.log (1-d/n) + c*d ≤ 2*d^2/n := by
  exact DenseMoments.deficit c n d s hc hn hs hd hu

theorem tailStep (u v : ℝ) :
    u * Real.exp (1-u+v) ≤ Real.exp v := by
  exact DenseMoments.tailStep u v

theorem summation (p q : ℕ → ℝ) (C r : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ r) (hu : r < 1)
    (hp : Summable p) (hq : Summable q) (he : ∀ i, |p i - q i| ≤ C*r^i) :
    |(∑' i, p i) - ∑' i, q i| ≤ C/(1-r) := by
  exact DenseMoments.summation p q C r hc hr hu hp hq he

theorem scaling (m n i j e : ℕ) (h : n + e = m + i + j)
    (c : ℝ) (hc : c * n = 2*(m:ℝ)) :
    (2:ℝ)^m * c^i * c^j * (n:ℝ)^e * (m:ℝ)^m * (n:ℝ)^n =
      (n:ℝ)^(2*m) * (n:ℝ)^i * (n:ℝ)^j * c^e * c^n := by
  exact DenseMoments.scaling m n i j e h c hc

theorem balance (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0) :
    2*edges c q = (c-q)*(1-q/c-(c-q)*q/c) ∧
    trees c q / (1-q/2) + vertices c q / (1-q) + edges c q * q/(1-q)^2 = 1 := by
  exact DenseMoments.balance c q hc hx hy

theorem fourier (F : ℕ → ℝ → ℂ) (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hu : ∀ n x, ‖F n x‖ ≤ Real.exp (-a*x^2))
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (phase b t x))) :
    Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (((Real.pi:ℂ)/b)^(1/2:ℂ) * Complex.exp (-(t:ℂ)^2/(4*b)))) := by
  exact DenseMoments.fourier F a b t ha hb hm hu hp

theorem reduction (u v b A B s t d G h : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : b ≠ 0) (ha : A ≠ 0) (hz : B ≠ 0)
    (hd : d = 2*b/v-2) (hg : G = A-4*b+4*b^2/v) (hh : h = b-u-v) :
    b*u*v*A*B * det u v b A B s t d =
      G*(h*(B+u*s^2+v*t^2)+(u*s+v*t)^2) - 4*b^2*h*t^2 := by
  exact DenseMoments.reduction u v b A B s t d G h hu hv hb ha hz hd hg hh

theorem slopes (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0) :
    trees c q * slope q + vertices c q * (1/(1-q)^2) =
      1 - (c/2-1)*q/(1-q)^2 ∧
    sizeVar c q + trees c q * slope q ^ 2 + vertices c q * (1/(1-q)^2)^2 =
      (1-q^2/c)/(1-q)^2 + 2*q/(1-q)^2 - (c/2-1)*(q/(1-q)^2)^2 := by
  exact DenseMoments.slopes c q hc hx hy

theorem determinant (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0)
    (hu : trees c q ≠ 0) (hv : vertices c q ≠ 0) (hb : edges c q ≠ 0)
    (ha : degreeVar c q ≠ 0) (hz : sizeVar c q ≠ 0) :
    precisionDet c q =
      c/((1-q)*trees c q*vertices c q*degreeVar c q*sizeVar c q) := by
  exact DenseMoments.determinant c q hc hx hy hu hv hb ha hz

theorem positive (u v b A B s t d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < A) (hz : 0 < B) (he : 0 < det u v b A B s t d)
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < entryA u b A B s * x^2 + 2*entryB b A B s t d*x*y + entryC v b A B t d*y^2 := by
  exact DenseMoments.positive u v b A B s t d hu hv ha hz he x y hne

theorem localMass {I : Type} [Fintype I] (p q : I → ℝ) (s : Finset I)
    (e f : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1)
    (he : 0 ≤ e) (hs : ∀ i ∈ s, (1-e)*q i ≤ p i)
    (hf : 1-f ≤ ∑ i ∈ s, q i) :
    ∑ i, |p i-q i| ≤ 2*(e+f) := by
  exact DenseMoments.localMass p q s e f hp hq hu hv he hs hf

theorem totalVariation {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p q : ∀ n, I n → ℝ) (s : ℕ → ∀ n, Finset (I n))
    (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ n i, 0 ≤ q n i)
    (hu : ∀ n, ∑ i, p n i = 1) (hv : ∀ n, ∑ i, q n i = 1)
    (hl : ∀ k, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ i ∈ s k n, (1-e)*q n i ≤ p n i)
    (ht : ∀ e : ℝ, 0 < e → ∃ k, ∀ᶠ n in atTop, 1-e ≤ ∑ i ∈ s k n, q n i) :
    Tendsto (fun n => ∑ i, |p n i - q n i|) atTop (𝓝 0) := by
  exact DenseMoments.totalVariation p q s hp hq hu hv hl ht

theorem productLaw {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p q a b c : ∀ n, I n → ℝ) (s : ℕ → ∀ n, Finset (I n))
    (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ n i, 0 ≤ q n i)
    (hu : ∀ n, ∑ i, p n i = 1) (hv : ∀ n, ∑ i, q n i = 1)
    (hl : ∀ k, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ i ∈ s k n,
      q n i * a n i * b n i * c n i ≤ p n i ∧
      1-e ≤ a n i ∧ 1-e ≤ b n i ∧ 1-e ≤ c n i)
    (ht : ∀ e : ℝ, 0 < e → ∃ k, ∀ᶠ n in atTop, 1-e ≤ ∑ i ∈ s k n, q n i) :
    Tendsto (fun n => ∑ i, |p n i - q n i|) atTop (𝓝 0) := by
  exact DenseMoments.productLaw p q a b c s hp hq hu hv hl ht

end DenseMomentsChallenge
