module

public import DeficiencyTime.Thinning

public section
open Finset Function Filter Topology
open DeficiencyTime
open scoped Classical

namespace DeficiencyTimeChallenge

theorem reverseHit {Ω : Type} [Fintype Ω] (m d : ℕ) (D : Ω → ℕ → ℕ)
    (del : Ω → Fin m → ℕ) (w : Ω → ℝ) (f : Ω → Fin m → ℝ)
    (σ : Fin m → Equiv.Perm Ω) (hm : ∀ h, Monotone (D h))
    (hs : ∀ i h, D (σ i h) m = D h m ∧ D (σ i h) (m-1) = del h i ∧ w (σ i h) = f h i) :
    (m:ℝ) * ∑ h, hit d m (D h) (w h) = ∑ h, ∑ i, exposed d (D h m) (del h i) (f h i) := by
  exact DeficiencyTime.reverseHit m d D del w f σ hm hs

theorem dropLaw (l : Bool) (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    loss l a b ≤ 2 ∧
    (1 ≤ loss l a b ↔ (a ≥ 4 ∨ b ≥ 4)) ∧
    (2 ≤ loss l a b ↔ if l then a ≥ 5 else a ≥ 4 ∧ b ≥ 4) := by
  exact DeficiencyTime.dropLaw l a b ha hb

theorem meanCount {Ω A B : Type} [Fintype Ω] (p : Ω → ℝ)
    (a : Finset A) (b : Finset B) (x : Ω → A → ℝ) (y : Ω → B → ℝ)
    (u v : ℝ) (hx : ∀ i ∈ a, ∑ h, p h * x h i = u)
    (hy : ∀ i ∈ b, ∑ h, p h * y h i = v) :
    ∑ h, p h * ((∑ i ∈ a, x h i) + ∑ i ∈ b, y h i) = a.card * u + b.card * v := by
  exact DeficiencyTime.meanCount p a b x y u v hx hy

theorem splitPath (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (n+1), markedSum F i =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n+1-a), F a b := by
  exact DeficiencyTime.splitPath n F

theorem crossingLaw {Ω K E : Type} [Fintype Ω] [Fintype K] (m d : ℕ) (D : Ω → ℕ → ℕ)
    (del : Ω → Fin m → ℕ) (w : Ω → ℝ) (f : Ω → Fin m → ℝ)
    (σ : Fin m → Equiv.Perm Ω) (hm : ∀ h, Monotone (D h))
    (hs : ∀ i h, D (σ i h) m = D h m ∧ D (σ i h) (m-1) = del h i ∧ w (σ i h) = f h i)
    (eligible : K → Finset E) (F : Ω → K → E → ℝ) (p : K → ℝ) (Z : ℝ)
    (hf : ∀ h, (∑ i, exposed d (D h m) (del h i) (f h i)) =
      ∑ k, ∑ e ∈ eligible k, F h k e)
    (hz : ∀ k, ∀ e ∈ eligible k, ∑ h, F h k e = p k * Z) :
    (m:ℝ) * ∑ h, hit d m (D h) (w h) = (∑ k, p k * (eligible k).card) * Z := by
  exact DeficiencyTime.crossingLaw m d D del w f σ hm hs eligible F p Z hf hz

theorem shift (u : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hc : ∀ k, Tendsto (fun n => C n 0 k) atTop (𝓝 1))
    (hs : ∀ n i k, C n (i+1) k = C n i k - u n * C n i (k+1)) (i k : ℕ) :
    Tendsto (fun n => C n i k) atTop (𝓝 1) := by
  exact DeficiencyTime.shift u C hu hc hs i k

theorem localLimit (h : ℕ) (c t : ℝ) (ht : 0 < t)
    (m x b f g : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 (1/2)))
    (hx : Tendsto x atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 (4*h)))
    (hf : Tendsto f atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun n => f n * b n * g n / (2 * x n * m n)) atTop (𝓝 (4*h*c/t)) := by
  exact DeficiencyTime.localLimit h c t ht m x b f g hm hx hb hf hg

theorem exhaust {I : Type} [Fintype I] (p q : I → ℝ) (s : Finset I)
    (e d : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i ≤ 1) (hv : ∑ i, q i ≤ 1)
    (he : ∑ i ∈ s, |p i - q i| ≤ e) (hd : 1-d ≤ ∑ i ∈ s, q i) :
    ∑ i, |p i - q i| ≤ 2*(e+d) := by
  exact DeficiencyTime.exhaust p q s e d hp hq hu hv he hd

theorem ratio (j : ℕ) (hj : 0 < j) (a : ℝ) (ha : 0 < a)
    (b c r : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (4*j)))
    (hc : Tendsto c atTop (𝓝 (8*j*((j:ℝ)-1)/6))) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => c n / (b n * r n)) atTop (𝓝 (((j:ℝ)-1)/(3*a))) := by
  exact DeficiencyTime.ratio j hj a ha b c r hb hc hr

theorem reciprocal (p : ℕ → ℝ) (C : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hp : ∀ k ≤ K, ∑ i ∈ range k, p (i+1) ≤ C*k^2) :
    ∑ i ∈ range K, p (i+1) / (i+1:ℝ) ≤ 2*C*K := by
  exact DeficiencyTime.reciprocal p C K hC hp

theorem moments (u : ℝ) (C : ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0))
    (hc : ∀ a k, Tendsto (fun n => μ n ^ k * C n a k) atTop (𝓝 1)) (b a k : ℕ) :
    Tendsto (fun n => μ n ^ (k+2*b) * derivatives u (C n) b a k)
      atTop (𝓝 (∏ i ∈ range b, (u+k+2*i))) := by
  exact DeficiencyTime.moments u C μ hμ hc b a k

theorem average {Ω I : Type} [Fintype Ω] [Fintype I] (p : Ω → ℝ)
    (y : Ω → I → ℝ) (a b : ℝ) (hd : ∀ i, ∑ h, p h * y h i * y h i = a)
    (ho : ∀ i j, i ≠ j → ∑ h, p h * y h i * y h j = b) :
    ∑ h, p h * (∑ i, y h i)^2 =
      (Fintype.card I:ℝ) * a + Fintype.card I * ((Fintype.card I:ℝ) - 1) * b := by
  exact DeficiencyTime.average p y a b hd ho

theorem depth (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    q ≤ arm q n ∧ arm q n ≤ 1 ∧ arm q n - q ≤ (2*(1-q)/(2-q))^n := by
  exact DeficiencyTime.depth q hq hu n

theorem survive (q : ℝ) (hq : 0 < q) (hu : q ≤ 1) :
    Tendsto (fun n => arm q n ^ 4) atTop (𝓝 (q^4)) := by
  exact DeficiencyTime.survive q hq hu

theorem rectangle {Ω I : Type} [Fintype Ω] [Fintype I] (p : Ω → ℝ)
    (x y : Ω → I → ℕ) (a : I → ℕ)
    (hp : ∀ h, 0 ≤ p h) (hxy : ∀ h i, x h i ≤ y h i) :
    0 ≤ ∑ h, p h * (below (x h) a - below (y h) a) ∧
    (∑ h, p h * (below (x h) a - below (y h) a)) ≤
      ∑ i, ((∑ h, p h * cap (a i) (y h i)) - ∑ h, p h * cap (a i) (x h i)) := by
  exact DeficiencyTime.rectangle p x y a hp hxy

end DeficiencyTimeChallenge
