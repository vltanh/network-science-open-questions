module

public import HashimotoEdge.Main

public section
open Finset Filter Topology
open scoped Classical
open HashimotoEdge

namespace HashimotoEdgeChallenge

theorem reality (z : ℂ) (a b : ℝ) (hb : b < ‖z‖^2)
    (he : z^2 - (a:ℂ)*z + (b:ℂ) = 0) : z.im = 0 := by
  exact HashimotoEdge.reality z a b hb he

theorem compactification {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (T : Finset ι) (d : ι → ℕ) (l : ℕ → ι → ℕ)
    (z : ℕ → ℂ) (x : ℂ) (hx : ‖x‖ < 1) (hz : Tendsto z atTop (𝓝 x))
    (hf : ∀ i ∈ T, ∀ n, l n i = d i) (hu : ∀ i ∉ T, Tendsto (fun n => l n i) atTop atTop)
    (hr : ∀ n, (1 - H * Matrix.diagonal (fun i => z n ^ l n i)).det = 0) :
    (1 - H * Matrix.diagonal (fun i => if i ∈ T then x ^ d i else 0)).det = 0 := by
  exact HashimotoEdge.compactification H T d l z x hx hz hf hu hr

theorem geometricTail (q u : ℝ) (a p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^a < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(a*n)) := by
  exact HashimotoEdge.geometricTail q u a p hq hu ht

theorem errorSeries (s : ℝ) (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (hs : 0 < s) (hc : 0 ≤ C)
    (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ Metric.ball (0:ℂ) (1/s), HasSum (fun n => e n * z^n) (E z) := by
  exact HashimotoEdge.errorSeries s e C p hs hc he

theorem termSeries (a b z : ℂ) (h : ℕ) (hz : ‖b*z‖ < 1) :
    HasSum (fun n => term a b h n * z^n) (a / (1-b*z)^(h+1)) := by
  exact HashimotoEdge.termSeries a b z h hz

theorem clearing (s : ℝ) (g : ℕ → ℂ) (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ)
    (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (U : Set ℂ) (F : ℂ → ℂ)
    (hs : 0 < s) (hc : 0 ≤ C) (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n)
    (hg : ∀ n, g n = e n + ∑ i ∈ I, term (a i) (b i) (h i) n)
    (h₀ : 0 ∈ U) (hu : IsPreconnected U) (hl : U ⊆ Metric.ball 0 (1/s))
    (ha : AnalyticOnNhd ℂ F U) (hf : ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => g n * z^n) (F z)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ U, den I b h z * F z = H z := by
  exact HashimotoEdge.clearing s g I a b h e C p U F hs hc he hg h₀ hu hl ha hf

theorem finitePoles (s : ℝ) (g : ℕ → ℂ) (X : Set ℝ) (hs : 0 < s)
    (hf : Fits s g) (hp : Poles s g X) : X.Finite := by
  exact HashimotoEdge.finitePoles s g X hs hf hp

theorem exclude (X B : Set ℝ) (x : ℝ) (ha : Across X x) (hg : Gap B x) :
    (X \ B).Infinite := by
  exact HashimotoEdge.exclude X B x ha hg

theorem cascade (B S : ℕ → Set ℝ) (L n : ℕ) (hl : L < n)
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x) :
    (fresh B S n).Infinite := by
  exact HashimotoEdge.cascade B S L n hl h₀ hg ha

theorem strong (x y : ℂ) (q : ℝ) (hxy : x*y = (q:ℂ))
    (hq : 0 < q) (hx : ‖x‖ < Real.sqrt q) : Real.sqrt q < ‖y‖ := by
  exact HashimotoEdge.strong x y q hxy hq hx

theorem positions (r h v e : ℕ) (hd : 3*v+h ≤ 2*e) (hr : e = r+v) :
    v+h ≤ 2*r ∧ e+h ≤ 3*r ∧ (e+h = 3*r ↔ 3*v+h = 2*e) := by
  exact HashimotoEdge.positions r h v e hd hr

theorem residual {ι : Type} (I : Finset ι) (c : ι → ℝ) (u : ℝ)
    (a l m : ℕ) (v : ι → ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : m ≤ l) (hc : ∀ i ∈ I, 0 ≤ c i) (hv : ∀ i ∈ I, a ≤ v i) :
    (∑ i ∈ I, c i * u^(v i * l)) ≤
       u^(a * (l-m)) * ∑ i ∈ I, c i * u^(v i * m) := by
  exact HashimotoEdge.residual I c u a l m v hu hu' hm hc hv

theorem parity (s a b : ℂ) (h m : ℕ) :
    term a s h (2*m) + term b (-s) h (2*m) =
      (a+b) * (((2*m+h).choose h):ℂ) * (s^2)^m ∧
    term a s h (2*m+1) + term b (-s) h (2*m+1) =
      s*(a-b) * (((2*m+1+h).choose h):ℂ) * (s^2)^m := by
  exact HashimotoEdge.parity s a b h m

theorem pairedSeries (q z : ℂ) (h : ℕ) (hz : ‖q*z^2‖ < 1) :
    HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m)) (1/(1-q*z^2)^(h+1)) ∧
    HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m+1)) (z/(1-q*z^2)^(h+1)) := by
  exact HashimotoEdge.pairedSeries q z h hz

theorem budget (i r v e h g p : ℕ) (hr : r ≤ i)
    (hd : 3*v+h ≤ 2*e) (he : e = r+v) (hg : g ≤ e)
    (hp : p ≤ e-g + 2*(i-r)+1) :
    p+h+g ≤ 3*i+1 ∧
    (3*i+1 ≤ p → r = i ∧ v = 2*i ∧ h = 0 ∧ g = 0) ∧
    (1 ≤ h+g → 3*i ≤ p → r = i ∧ v+h = 2*i ∧ h+g = 1) := by
  exact HashimotoEdge.budget i r v e h g p hr hd he hg hp

theorem portPairs (a b c : ℕ) (ha : a+b = 2) (hb : b+c = 2) (hc : c+a = 2) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  exact HashimotoEdge.portPairs a b c ha hb hc

theorem factors (D d q : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hD : 0 < D) (hd : 2 < d) (hq : 0 < q) :
    (D*d*q*(d-2))^(2*i)/(D*d*q)^(3*i) = scale D d q ^ i ∧
    (D*d*q*(d-2))^(2*i-1)*(d-2)/(D*d*q)^(3*i-1) = scale D d q ^ i ∧
    (D*d*q*(d-2))^(2*i-2)*(q*(d-2))/(D*d*q)^(3*i-2) = scale D d q ^ i * q/(d-2) := by
  exact HashimotoEdge.factors D d q i hi hD hd hq

theorem marked (i : ℕ) (N C : ℝ) (hi : 1 ≤ i) :
    (2*(N*(6*(i:ℝ)-3)/(12*i)) * ((6*(i:ℝ)-2)/(6*i-3))) =
      (3*(i:ℝ)-1)/(3*i)*N ∧
    (2 ≤ i → ((3*(i:ℝ)-1)/(3*i)) * (1/2) * (6*i/(6*i-6)) * 4 * (3*i-3) * C =
      2*(3*(i:ℝ)-1)*C) := by
  exact HashimotoEdge.marked i N C hi

theorem cancellation (q x : ℂ) (hq : q ≠ 0) (hx : x ≠ 0) (hne : q ≠ x^2) :
    oddFactor q x + oddFactor q (q/x) = 0 := by
  exact HashimotoEdge.cancellation q x hq hx hne

theorem firstLap (q : ℂ) (m h : ℕ) (I : Finset ℕ) (x : ℕ → ℂ)
    (hq : q ≠ 0) (h₁ : q ≠ 1) (hx : ∀ i ∈ I, x i ≠ 0 ∧ q ≠ (x i)^2) :
    (∑ i ∈ I, (oddFactor q (x i) + oddFactor q (q/x i))) +
        m * oddFactor q 1 + (m+h:ℕ) * oddFactor q (-1) = -(h:ℂ)*q/(q-1) := by
  exact HashimotoEdge.firstLap q m h I x hq h₁ hx

theorem oddSum (q B : ℝ) (t : ℕ → ℝ) (N : ℕ) (hq : 1 < q) (hB : 0 ≤ B)
    (ht : ∀ k : ℕ, 0 ≤ t k ∧ t k ≤ B*q^k) :
    Summable (oddTail q t) ∧
    (∑' j, oddTail q t (j+N)) ≤ B*(q/(q-1))^2*(1/q)^N := by
  exact HashimotoEdge.oddSum q B t N hq hB ht

theorem boundary (A q h b C T : ℝ) (i : ℕ) (H : ℝ)
    (hmark : H = 2*(3*(i:ℝ)-1)*C) :
    A^i*H*(-h*q/(q-1)+T) + A^i*H*b*h*q/(q-1) =
      A^i*(2*(3*(i:ℝ)-1)*C)*((b-1)*h*q/(q-1)+T) := by
  exact HashimotoEdge.boundary A q h b C T i H hmark

theorem obstruction (s : ℝ) (f : ℕ → ℂ) (B S : ℕ → Set ℝ) (u n : ℕ)
    (hs : 0 < s) (hu : u < n) (h₀ : (fresh B S u).Nonempty)
    (hg : ∀ j ≥ u, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ u, ∀ x ∈ fresh B S j, Across (S (j+1)) x)
    (hp : Poles s f (fresh B S n)) : ¬ Fits s f := by
  exact HashimotoEdge.obstruction s f B S u n hs hu h₀ hg ha hp

end HashimotoEdgeChallenge
