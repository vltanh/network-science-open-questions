module

public import LateClique.Process

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN EXPOSURE DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- Probability that a Poisson variable of mean x is less than r, for x nonnegative. -/
def poisson (r : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ range r, x^i / i.factorial

def ratio (d : ℕ) (G : Graph V) : ℝ :=
  (2:ℕ)*(#(active d univ G):ℝ) / #(options d univ G)

def stepSize (d : ℕ) (G : Graph V) : ℝ :=
  ratio d G + (4:ℕ)*(ratio d G)^2

/-- Remaining Poisson mass for the vertices with residual degree greater than b. -/
def mass (d b : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  ∑ v, poisson (d - deg G v - b) x

/-- Stopped expectation at a step horizon or before exceeding the remaining exposure. -/
def observe (d : ℕ) (f : Graph V → ℝ → ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, x => f G x
  | t+1, G, x =>
    if (options d univ G).Nonempty ∧ stepSize d G ≤ x then
      (∑ p ∈ options d univ G,
        observe d f t (link G p.1 p.2) (x-stepSize d G)) / #(options d univ G)
    else f G x

end LateClique
-- END EXPOSURE DEFINITIONS

-- BEGIN CLOCK DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- Payoff after t steps, subtracting each exposure increment from x, even after the budget expires. -/
def track (d : ℕ) (f : Graph V → ℝ → ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, x => f G x
  | t+1, G, x =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G,
        track d f t (link G p.1 p.2) (x-stepSize d G)) / #(options d univ G)
    else track d f t G x

def singles (d : ℕ) (G : Graph V) : Prop := ∀ v, d - deg G v ≤ 1

def ready (d : ℕ) (G : Graph V) : Prop :=
  singles d G ∧ ∀ x ∈ active d univ G, ∀ y ∈ active d univ G, ¬ G x y

def center (d m i : ℕ) : ℝ :=
  Real.log ((m:ℝ) * (Real.log m)^(d-1) / (((2:ℕ)*(d-1).factorial*i:ℕ):ℝ))

def clockSuccess (d m i : ℕ) (ε : ℝ) : ℝ :=
  track d (fun G x => if ready d G ∧ |x| ≤ ε then 1 else 0) (d*m/2-i)
    (emptyGraph : Graph (Fin m)) (center d m i)

end LateClique
-- END CLOCK DEFINITIONS
