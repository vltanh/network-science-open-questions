module

public import TopLine.Answer

public section
open Finset Filter Topology
open TopLine
open scoped Classical

namespace TopLineChallenge

theorem eliminate (n v m z q a b c : ℝ)
    (hv : n*q = v*q + (v+m+3/2)*a + (m+3/2)*b + z)
    (he : 2*m*z = (v+1)^2*a + one m (v+1)*b + two m*c) :
    2*m*(n-v)*q = left m v*a + middle m v*b + two m*c := by
  exact TopLine.eliminate n v m z q a b c hv he

theorem coefficients (m v : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m) :
    0 ≤ left m v ∧ left m v ≤ 30*m^2 ∧
    0 ≤ middle m v ∧ middle m v ≤ 30*m^2 ∧
    m^2 ≤ two m ∧ two m ≤ 30*m^2 := by
  exact TopLine.coefficients m v hm hv hu

theorem factorials (k : ℕ) (p M : ℝ) (hp : 1 ≤ p) (hm : 1 ≤ M) :
    firstMoment p k + secondMoment p k ≤
      30*M^2 + 2*thirdMoment p k/M := by
  exact TopLine.factorials k p M hp hm

theorem moments {ι : Type} [Fintype ι] (k : ι → ℕ) (w : ι → ℝ) (p M : ℝ)
    (hp : 1 ≤ p) (hm : 1 ≤ M) (hw : ∀ i, 0 ≤ w i)
    (h : (∑ i, w i * thirdMoment p (k i)) ≤ 2 * M^3 * ∑ i, w i) :
    (∑ i, w i * (firstMoment p (k i) + secondMoment p (k i))) ≤
      34*M^2 * ∑ i, w i := by
  exact TopLine.moments k w p M hp hm hw h

theorem cubic (n v m q a b c : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 2*m*(n-v)*q = left m v*a + middle m v*b + two m*c) :
    m*c ≤ 2*n*q := by
  exact TopLine.cubic n v m q a b c hm hv hu hq ha hb hc h

theorem ratio (n v m M q a b c : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m)
    (hn : 2*v ≤ n) (hM : 1 ≤ M) (he : (m+1)*M^3 = n)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 2*m*(n-v)*q = left m v*a + middle m v*b + two m*c)
    (hs : b+c ≤ 34*M^2*a) : M*q ≤ 1050*a := by
  exact TopLine.ratio n v m M q a b c hm hv hu hn hM he hq ha hb hc h hs

theorem mixture (m : ℝ) (hm : 0 < m) (j : ℕ) :
    model m 0 = 1 ∧ model m (j+1) = shift (m+3*j) * model m j := by
  exact TopLine.mixture m hm j

theorem dirty (m v u w : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m)
    (ha : 0 ≤ u) (hb : 0 ≤ w) :
    (one m v*u + v^2*w) / (two m + one m v*u + v^2*w) ≤ 10*(u+w) := by
  exact TopLine.dirty m v u w hm hv hu ha hb

theorem hazardBound (r m D u : ℝ) (hr : 1 ≤ r) (hm : r ≤ m) (hu : m ≤ 3*r)
    (hD : two m ≤ D) (ha : 0 ≤ u) :
    |(5/4 + u/2)/D - hazard (3*r)| ≤
      5/(4*r^2) * ((D-two m)/D) + u/(2*r^2) + 2*(3*r-m)/r^3 := by
  exact TopLine.hazardBound r m D u hr hm hu hD ha

theorem harmonic (v : ℕ → ℕ) (R N n : ℕ) (hr : 1 ≤ R) (h : Monotone v)
    (hlo : ∀ i ∈ Ico R N, 1 ≤ v i) (hhi : ∀ i ∈ Ico R N, v i ≤ n) :
    (∑ i ∈ (Ico R N).filter (fun i => v (i+1) = v i+1),
      1/((i:ℝ)*v i)) ≤ (∑ j ∈ Icc 1 n, 1/(j:ℝ)) / R := by
  exact TopLine.harmonic v R N n hr h hlo hhi

theorem accumulated (s p f a : ℕ → ℝ) (n : ℕ) (h : s 0 = p 0)
    (hs : ∀ i, s (i+1) = s i - f i)
    (hp : ∀ i, p (i+1) = (1-a i)*p i)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    |s n-p n| + (∑ i ∈ range n, |f i - a i*p i|) ≤
      2 * ∑ i ∈ range n, |f i - a i*s i| := by
  exact TopLine.accumulated s p f a n h hs hp ha

theorem normalized (s p f a : ℕ → ℝ) (c : ℝ) (l n : ℕ) (hl : l ≤ n)
    (hc : 0 < c) (hs : ∀ i, s (i+1) = s i - f i)
    (hp : ∀ i, p (i+1) = (1-a i)*p i) (hb : ∀ i, c ≤ p i) :
    c * |s n/p n - s l/p l| ≤ ∑ i ∈ Ico l n, |f i - a i*s i| := by
  exact TopLine.normalized s p f a c l n hl hc hs hp hb

theorem coefficientsOne (r : ℝ) (hr : 1 ≤ r) (b : ℝ) :
    (3*r+3)/(3*r+2) * (two (3*r-1)*adjacent r + one (3*r) (2*r)) / two (3*r) =
      adjacent (r+1) ∧
    (3*r+3)/(3*r+2) * ((two (3*r-1)-5/4)*b + one (3*r) (2*r)-1/2) /
      (two (3*r)-5/4) =
      (3*r-1)/(3*r)*b + (12*r+7)/(3*(3*r+2)) := by
  exact TopLine.coefficientsOne r hr b

theorem correction (b : ℕ → ℝ) (hb : b 1 = 3/5)
    (hs : ∀ r : ℕ, 1 ≤ r → b (r+1) = (3*(r:ℝ)-1)/(3*r)*b r + (12*r+7)/(3*(3*r+2)))
    (r : ℕ) (hr : 1 ≤ r) :
    b r - adjacent r = product r/10 - (r:ℝ)/((3*r-1)*(6*r-1)) := by
  exact TopLine.correction b hb hs r hr

theorem exchange (f : ℕ → ℕ → ℝ) (s p e : ℕ → ℝ) (a : ℝ)
    (hf : ∀ r, Tendsto (fun n => f n r) atTop (𝓝 (p r)))
    (hp : Tendsto p atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ r, ∀ᶠ n in atTop, |s n - f n r| ≤ e r) :
    Tendsto s atTop (𝓝 a) := by
  exact TopLine.exchange f s p e a hf hp he h

end TopLineChallenge
