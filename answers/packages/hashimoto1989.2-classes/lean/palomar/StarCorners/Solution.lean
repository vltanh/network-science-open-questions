module

public import StarCorners.Spectrum

public section
open Finset Polynomial Matrix
open StarCorners
open scoped Classical

namespace StarCornersChallenge

theorem averageAgain {ι : Type} (s : Finset ι) (x : ι → ℂ) :
    average s (average s x) = average s x := by
  exact StarCorners.averageAgain s x

theorem incidence {V W I : Type} [Fintype I] (v : I → V) (w : I → W)
    (a : Finset V) (b : Finset W) (d e : ℕ) (x : V → ℂ) (i : I) :
    liftSide v a d (liftSide w b e (pull v x)) i =
      classSum v w a (classSum w v b x) (v i) / ((d : ℂ) * e) := by
  exact StarCorners.incidence v w a b d e x i

theorem axisTest (Y : Mat) : irreducible E Y ↔ Y 0 1 ≠ 0 ∧ Y 1 0 ≠ 0 := by
  exact StarCorners.axisTest Y

theorem normalize (Y : Mat) (hy : Y * Y = Y) (hs : irreducible E Y) :
    Y 0 0 ≠ 0 ∧ Y 0 0 ≠ 1 ∧ Y 0 1 ≠ 0 ∧
    change (Y 0 1) * Y = F (Y 0 0) * change (Y 0 1) := by
  exact StarCorners.normalize Y hy hs

theorem standard (c : ℂ) :
    E * E = E ∧ F c * F c = F c ∧ E * F c * E = c • E ∧
    (irreducible E (F c) ↔ c ≠ 0 ∧ c ≠ 1) := by
  exact StarCorners.standard c

theorem sandwich {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (x : A) (hx : x ∈ Algebra.adjoin ℂ ({p,q} : Set A)) :
    ∃ f : Polynomial ℂ, p * x * p = corner p q f := by
  exact StarCorners.sandwich p q hp hq x hx

theorem scalarEval (c : ℂ) (f : Polynomial ℂ) : corner E (F c) f = f.eval c • E := by
  exact StarCorners.scalarEval c f

theorem detect {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (ha : allowed p q c) (Y : Mat) (hy : (0,Y) ∈ paired p q c) : Y = 0 := by
  exact StarCorners.detect p q hp hq c hc ho ha Y hy

theorem classify {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (hgen : Algebra.adjoin ℂ ({p,q} : Set A) = ⊤) :
    realizes p q c ↔ allowed p q c := by
  exact StarCorners.classify p q hp hq c hc ho hgen

theorem rootTest {A : Type} [Ring A] [Algebra ℂ A] (p q : A) (g : Polynomial ℂ)
    (hg : g.Monic) (hz : corner p q g = 0)
    (hmin : ∀ f : Polynomial ℂ, corner p q f = 0 → f ≠ 0 → g.natDegree ≤ f.natDegree)
    (c : ℂ) : allowed p q c ↔ g.eval c = 0 := by
  exact StarCorners.rootTest p q g hg hz hmin c

theorem finiteTest {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : Module.End ℂ V) (U : Submodule ℂ V) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (hq : ∀ x, Q (Q x) = Q x) (v : V) (hv : P v = v) :
    (v ∈ U ∧ Q v ∈ U ∧ P (Q v) = c • v) ↔
    (∃ w ∈ U, v ∈ U ∧ P w = 0 ∧ Q v = c • v + (c * (1-c)) • w ∧
      Q w = v + (1-c) • w) := by
  exact StarCorners.finiteTest P Q U c hc ho hq v hv

theorem scalarQuotient {A : Type} [Ring A] [Algebra ℂ A]
    (h : Function.Surjective (algebraMap ℂ A)) :
    Nonempty (A →ₐ[ℂ] ℂ) ↔ (1 : A) ≠ 0 := by
  exact StarCorners.scalarQuotient h

theorem polynomialTest {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (hgen : Algebra.adjoin ℂ ({p,q} : Set A) = ⊤) :
    ∃ g : Polynomial ℂ, (g = 0 ∨ g.Monic) ∧ corner p q g = 0 ∧
      ∀ c : ℂ, c ≠ 0 → c ≠ 1 → (realizes p q c ↔ g.eval c = 0) := by
  exact StarCorners.polynomialTest p q hp hq hgen

end StarCornersChallenge
