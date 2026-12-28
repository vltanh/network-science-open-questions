module

public import ExcessSolver.Answer

public section
open Finset Function PowerSeries
open ExcessSolver
open scoped Classical

namespace ExcessSolverChallenge

theorem response (p : P) (f g : S) (n : ℕ) (hn : 0 < n)
    (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (he : ∀ i < n, coeff i f = coeff i g) :
    coeff n (sub f p) - coeff n (sub g p) =
      pivot p n * (coeff n f - coeff n g) := by
  exact ExcessSolver.response p f g n hn hf hg he

theorem construction (A : P) (ha : regular A) :
    ∃! f : S, coeff 0 f = 1 ∧ sub f A = 0 := by
  exact ExcessSolver.construction A ha

theorem slope (A : P) (f : S) (hf : coeff 0 f = 1) (he : sub f A = 0) :
    pivot A 1 * coeff 1 f = -origin (part 0 A) := by
  exact ExcessSolver.slope A f hf he

theorem instances : regular ordinary ∧ regular primed ∧
    -origin (part 0 ordinary) / pivot ordinary 1 = 1 ∧
    -origin (part 0 primed) / pivot primed 1 = -1 := by
  exact ExcessSolver.instances

theorem chain (p : P) (f : S) :
    D (sub f p) = X * sub f (part 0 p) + D f * sub f (part 1 p) +
      D (D f) * sub f (part 2 p) := by
  exact ExcessSolver.chain p f

theorem elimination (A p : P) (f : S) (he : sub f A = 0) :
    sub f (T A p) = sub f (H A) * D (sub f p) := by
  exact ExcessSolver.elimination A p f he

theorem jets (A G : P) (f : S) (he : sub f A = 0) (n s k : ℕ) :
    (sub f (H A))^(2*k) * D^[k] (X^s * f^n * sub f G) =
      X^s * f^n * sub f (jet A G n s k) := by
  exact ExcessSolver.jets A G f he n s k

theorem certificate {ι : Type} (I : Finset ι) (t : ι → Term)
    (A G : P) (f : S) (l h d : ℕ)
    (hf : coeff 0 f = 1) (he : sub f A = 0) (hw : origin (part 2 A) ≠ 0)
    (ho : ∀ i ∈ I, (t i).order ≤ h)
    (hc : A ∣ v^l * ∑ i ∈ I, numerator A G h (t i)) :
    ∑ i ∈ I, entry f (sub f G) d (t i) = 0 := by
  exact ExcessSolver.certificate I t A G f l h d hf he hw ho hc

theorem values (f g : S) (hf : coeff 0 f = 1) (n d : ℕ) :
    (newton f g d).eval (n:ℚ) = coeff d (f^n*g) := by
  exact ExcessSolver.values f g hf n d

theorem top (f g : S) (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (hl : coeff 1 f ≠ 0) (d : ℕ) :
    (newton f g d).natDegree = d ∧
    (newton f g d).leadingCoeff = (coeff 1 f)^d/(d.factorial:ℚ) := by
  exact ExcessSolver.top f g hf hg hl d

theorem sound (A G : P) (ha : regular A) (hg : origin G = 1) :
    ∃ f : S, coeff 0 f = 1 ∧ sub f A = 0 ∧
      (∀ d : ℕ, (newton f (sub f G) d).natDegree = d ∧
        (newton f (sub f G) d).leadingCoeff =
          (-origin (part 0 A)/pivot A 1)^d/(d.factorial:ℚ) ∧
        ∀ n : ℕ, (newton f (sub f G) d).eval (n:ℚ) = coeff d (f^n * sub f G)) ∧
      ∀ {ι : Type} (I : Finset ι) (t : ι → Term) (l h d : ℕ),
        (∀ i ∈ I, (t i).order ≤ h) →
        (A ∣ v^l * ∑ i ∈ I, numerator A G h (t i)) →
        ∑ i ∈ I, entry f (sub f G) d (t i) = 0 := by
  exact ExcessSolver.sound A G ha hg

end ExcessSolverChallenge
