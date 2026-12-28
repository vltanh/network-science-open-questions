module

public import StoppingBasis.Coordinates

public section
open Finset Function Matrix
open StoppingBasis
open scoped Classical

namespace StoppingBasisChallenge

theorem telescope (n N : ℕ) (hn : 0 < n) (s : ℕ → ℚ) :
    ∑ j ∈ range N, weight n (j+1) * ((n:ℚ)^2 * s j - 2 * (j+1:ℚ) * s (j+1)) =
      s 0 - 2^N * (N.factorial : ℚ) / (n:ℚ)^(2*N) * s N := by
  exact StoppingBasis.telescope n N hn s

theorem productProbe {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f g : ℕ → K) :
    conv f g p = f p * g 0 + f 0 * g p ∧
    conv f g (p+1) =
      f (p+1) * g 0 + f p * g 1 + f 1 * g p + f 0 * g (p+1) := by
  exact StoppingBasis.productProbe p f g

theorem forestProbe {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E U F : ℕ → K) (w : K) (h0 : E 0 = 1) (h1 : E 1 = 1) (he : E p = 1)
    (hu : U 1 = 1) (hv : U (p+1) = w^p)
    (hd : E (p+1) = conv E (fun j => U (j+1)) p)
    (hf : F p = 0) (hg : F (p+1) = w^p * F 1) :
    conv E F (p+1) = (1 + w^p) * (F 0 + F 1) := by
  exact StoppingBasis.forestProbe p E U F w h0 h1 he hu hv hd hf hg

theorem primeJump (p M : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : p ≤ M)
    (a b : ℕ → ZMod p)
    (hb : ∀ m, b m = a m + if p ≤ m then a (m-p) else 0) :
    primeSum p M b = primeSum p M a - a 0 := by
  exact StoppingBasis.primeJump p M hp hm a b hb

theorem scaledJump (p M : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : p ≤ M)
    (a b : ℕ → ZMod p) (c : ZMod p)
    (hb : ∀ m, b m = a m + if p ≤ m then c * a (m-p) else 0) :
    primeSum p M b = primeSum p M a - c * a 0 := by
  exact StoppingBasis.scaledJump p M hp hm a b c hb

theorem weightedDet {K : Type} [Field K] {R : ℕ}
    (u v : Fin R → K) (hu : ∀ j, u j ≠ 0) (hv : Injective v)
    (A : Matrix (Fin R) (Fin R) K) (hA : ∀ i j, A i j = v j ^ i.val * u j) :
    A.det ≠ 0 := by
  exact StoppingBasis.weightedDet u v hu hv A hA

theorem descent {K L S A : Type} [Field K] [Field L] [Field S] [CommRing A]
    {R : ℕ} (ι : K →+* L) (η : A →+* L) (σ : A →+* S) (he : Injective η)
    (C : Matrix (Fin R) (Fin R) K) (H : Matrix (Fin R) (Fin R) L)
    (W : Matrix (Fin R) (Fin R) A) (u v : Fin R → S)
    (hu : ∀ j, u j ≠ 0) (hv : Injective v)
    (hw : ∀ i j, σ (W i j) = v j ^ i.val * u j)
    (hc : C.map ι * H = W.map η)
    (b : Fin R → K) (g : Fin R → L) (hg : C.map ι *ᵥ g = ι ∘ b) :
    ∃! f : Fin R → K, C *ᵥ f = b ∧ g = ι ∘ f := by
  exact StoppingBasis.descent ι η σ he C H W u v hu hv hw hc b g hg

theorem pole {K : Type} [Field K] [CharZero K] (n d : ℕ) (hn : 0 < n) (hd : d ≤ 1)
    (u a : K) (hu : u ≠ 0) (ha : a ≠ 0) :
    (n:K) * ((n:K)+1-d) * u^2 * a ≠ 0 := by
  exact StoppingBasis.pole n d hn hd u a hu ha

theorem linearFactor {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (D : V →ₗ[K] V) (z : K) (hz : z ≠ 0) (f g : V) (he : D f - z • f = D (D g)) :
    ∃ h : V, D (D h) = f ∧ D h - z • h = g := by
  exact StoppingBasis.linearFactor D z hz f g he

theorem noTail {K : Type} [Field K] [CharZero K] (γ z : K) (hz : z ≠ 0)
    (s : ℤ) (h g : ℤ →₀ K)
    (ha : ∀ j, drift γ s h j + diff γ (diff γ g) j = 0)
    (hb : ∀ j, diff γ g j - z * g j + (h j - h (j-1)) = 0) :
    h = 0 ∧ g = 0 := by
  exact StoppingBasis.noTail γ z hz s h g ha hb

theorem noConstant {K : Type} [Field K] (a : ℤ → K) (ha : ∀ j, a j ≠ 0)
    (v : ℤ →₀ K) (c : K)
    (he : ∀ j, a j * v j - v (j+1) = if j = 0 then c else 0) :
    v = 0 ∧ c = 0 := by
  exact StoppingBasis.noConstant a ha v c he

theorem pivotBijective {K : Type} [Field K] (d : Row K →ₗ[K] Row K) (hd : pivot d) :
    Bijective d := by
  exact StoppingBasis.pivotBijective d hd

theorem basis {K : Type} [Field K] (b : Family K)
    (hb : ∀ i, pivot (diagonal b i)) : Bijective (assemble b) := by
  exact StoppingBasis.basis b hb

theorem response {K : Type} [Field K] (b : Family K) (φ : ℕ → Series K →ₗ[K] K)
    (ht : ∀ i j x, j < i → b i x j = 0) (hl : localTest φ) (hi : images φ b)
    (x : Series K) (n : ℕ) (hn : 0 < n) :
    φ n (assemble b x) = ∑ i ∈ range n, (n.choose (i+1) : K) * x (i+1) 0 := by
  exact StoppingBasis.response b φ ht hl hi x n hn

theorem nullspace {K : Type} [Field K] (b : Family K) (φ : ℕ → Series K →ₗ[K] K)
    (ht : ∀ i j x, j < i → b i x j = 0) (hl : localTest φ) (hi : images φ b)
    (f : Series K) (hb : ∀ i, pivot (diagonal b i)) :
    (∀ n, 0 < n → φ n f = 0) ↔
      ∃! x : Series K, assemble b x = f ∧ ∀ i, 0 < i → x i 0 = 0 := by
  exact StoppingBasis.nullspace b φ ht hl hi f hb

end StoppingBasisChallenge
