module

public import RankTilt.Comparison
public import RankTilt.Moments
public import RankTilt.Linearization
public import RankTilt.Critical

public section
open Finset
open RankTilt
open scoped Classical

namespace RankTiltChallenge

theorem product {V I : Type} [Fintype V] (s : Finset I)
    (w : V → ℝ) (y : I → V → ℝ) (a : I → ℝ)
    (h : ∀ u ∈ s.powerset, ∑ v, w v * ∏ i ∈ u, y i v ≤ ∏ i ∈ u, a i) :
    ∑ v, w v * ∏ i ∈ s, (1 + y i v) ≤ ∏ i ∈ s, (1 + a i) := by
  exact RankTilt.product s w y a h

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by
  exact RankTilt.difference σ τ w F hs ht

theorem increment (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by
  exact RankTilt.increment x y h

theorem corners (x y z w : ℝ) (hy : y ≤ x) (hz : z ≤ x) (hw : w ≤ x) :
    |Real.exp x - Real.exp y - Real.exp z + Real.exp w| ≤
      Real.exp x * ((x-y)*(x-z) + |x-y-z+w|) := by
  exact RankTilt.corners x y z w hy hz hw

theorem centered (p x y z : ℝ) :
    (p+x)*(p+y)*(p+z) =
      p^3 + p^2*(x+y+z) + p*(x*y+x*z+y*z) + x*y*z := by
  exact RankTilt.centered p x y z

theorem cover {V : Type} (s : Finset V) (g : V → ℝ) (D R : ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (hD : ∑ i ∈ s, g i ≤ D)
    (hR : ∑ i ∈ s, 1 / g i ≤ R) :
    (s.card : ℝ)^2 ≤ R * D := by
  exact RankTilt.cover s g D R hg hD hR

theorem normalize {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (u C : ℝ)
    (hu : 0 < u) (hC : 0 < C) (h : ∀ v, u ≤ w v ∧ w v ≤ C*u) (x : V) :
    1/C ≤ Fintype.card V * w x / (∑ i, w i) ∧ Fintype.card V * w x / (∑ i, w i) ≤ C := by
  exact RankTilt.normalize w u C hu hC h x

theorem rankMoment {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (y : I → V → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hy : ∀ i v, 0 ≤ y i v)
    (h : ∀ (U : Finset I) (a : I → V), (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x, w x * ∏ i, (1 + y i (label x i))) ≤
      Real.exp (K * ∑ i, ∑ v, y i v) := by
  exact RankTilt.rankMoment label w y K hk hy h

theorem assignmentBound {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    [Nonempty Ω] [Nonempty V] (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ)
    (hk : 0 < K)
    (h : ∀ (U : Finset I), U.Nonempty → ∀ a : I → V,
      exchanges D label F K (assigned label U a) U.card)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ x ∈ assigned label U a, tilted F b x) ≤ K^U.card := by
  exact RankTilt.assignmentBound D label F K hk h b hb U a

theorem centeredTests {I : Type} [Fintype I] (X : I → ℝ) (p : ℝ)
    (h : ∑ i, X i = (Fintype.card I : ℝ) * p) (e f : I) (z : ℝ) :
    (∑ i, ∑ j, (X e-X i)*(X f-X j)*z) =
      (Fintype.card I : ℝ)^2 * (X e-p)*(X f-p)*z := by
  exact RankTilt.centeredTests X p h e f z

theorem exponentialError (x y : ℝ) :
    |Real.exp y - Real.exp x - (y-x)*Real.exp x| ≤
      (y-x)^2 * (Real.exp y + Real.exp x) := by
  exact RankTilt.exponentialError x y

theorem mixedEstimate {Ω : Type} [Fintype Ω] [Nonempty Ω] (σ τ : Equiv.Perm Ω)
    (F B R : Ω → ℝ) (b : ℝ)
    (hs : ∀ x, B (σ x) = -B x) (ht : ∀ x, B (τ x) = -B x)
    (hr : ∀ x, R (σ x) = R x ∧ R (τ x) = R x)
    (h : ∀ x, |F (σ x) - F x| ≤ R x ∧ |F (τ x) - F x| ≤ R x ∧
      |F (σ (τ x)) - F x| ≤ R x) :
    |4 * mean F b B - b * mean F b (fun x => B x * mixed σ τ F x)| ≤
      6*b^2 * mean F b (fun x => |B x| * R x ^ 2) := by
  exact RankTilt.mixedEstimate σ τ F B R b hs ht hr h

theorem integrateDrift {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (L V ε : ℝ)
    (h : ∀ b ∈ Set.Ioo (0:ℝ) 1, |mean F b F - (L+b*V)| ≤ ε) :
    |Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) - (L + V/2)| ≤ ε := by
  exact RankTilt.integrateDrift F L V ε h

theorem seriesDerivative (k : ℕ) (z : ℝ) :
    HasDerivAt (series k) (series (k+1) z) z := by
  exact RankTilt.seriesDerivative k z

theorem seriesBounds (z : ℝ) (hz : 0 ≤ z) :
    1 ≤ series 0 z ∧ Real.log (series 0 z) ≤ min z (2 * Real.sqrt z) := by
  exact RankTilt.seriesBounds z hz

theorem degreeMeanBounds (z : ℝ) (hz : 0 < z) :
    0 < degreeMean z ∧ degreeMean z ^ 2 < z ∧ z ≤ degreeMean z * (degreeMean z + 1) := by
  exact RankTilt.degreeMeanBounds z hz

theorem criticalPoint :
    ∃! z : ℝ, 0 < z ∧ 3 * degreeMean z = 2 * Real.log (series 0 z) := by
  exact RankTilt.criticalPoint

theorem variational (u : ℝ) (hu : 0 < u)
    (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 < multiplier u ∧
    (∀ θ : ℝ, 0 < θ → ∃ z : ℝ, 0 < z ∧ rate θ z ≤ -2 * Real.log (multiplier u)) ∧
    (∀ z : ℝ, 0 < z → -2 * Real.log (multiplier u) ≤ rate (degreeMean u) z) := by
  exact RankTilt.variational u hu hc

theorem subcritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    c < multiplier u ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, 0 < θ →
      ∃ z : ℝ, 0 < z ∧ 2 * Real.log c + rate θ z ≤ -ε := by
  exact RankTilt.subcritical u c hu hc h

theorem supercritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    multiplier u < c ↔ ∃ θ : ℝ, 0 < θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, 0 < z →
      ε ≤ 2 * Real.log c + rate θ z := by
  exact RankTilt.supercritical u c hu hc h

end RankTiltChallenge
