module

public import ReceiverTest.ScoreDesign

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

def denom (x y b : ℝ) := 1 + x + y + b*x*y

def muProb (x y b : ℝ) := b*x*y/denom x y b

def tilt (x u : ℝ) := x * Real.exp u

def logPart (x y b u v : ℝ) :=
  Real.log (denom (tilt x u) (tilt y v) b) - Real.log (denom x y b) -
    (arcProb x y b * u + arcProb y x b * v)

def curvature (x y b u v : ℝ) :=
  let p := arcProb x y b
  let p' := arcProb y x b
  p*u^2 + p'*v^2 + 2*muProb x y b*u*v - (p*u+p'*v)^2

def third (x y b u v : ℝ) :=
  ∑ s : State, dyadWeight x y b s.1 s.2 *
    (((if s.1 then 1 else 0) - arcProb x y b)*u +
      ((if s.2 then 1 else 0) - arcProb y x b)*v)^3

def grad (x y b u v : ℝ) :=
  arcProb (tilt x u) (tilt y v) b - arcProb x y b

def slope (x y b u v : ℝ) :=
  arcProb x y b * (1-arcProb x y b) * u + (muProb x y b-arcProb x y b*arcProb y x b)*v

def muGrad (x y b u v : ℝ) :=
  muProb (tilt x u) (tilt y v) b - muProb x y b

def muSlope (x y b u v : ℝ) :=
  muProb x y b * ((1-arcProb x y b)*u+(1-arcProb y x b)*v)

def poissonPart (x u : ℝ) := x*(Real.exp u - 1 - u)

def poissonGrad (x u : ℝ) := x*(Real.exp u - 1)

/-- Bounds on one unordered dyad in a small neighbourhood of the true logits. -/
structure Estimates (L q x y b : ℝ) : Prop where
  mass : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
    ∀ s : State, (if s = (true,true) then q^2 else q) ≤
      L * dyadWeight (tilt x u) (tilt y v) b s.1 s.2
  gradient : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |grad x y b u v - slope x y b u v| ≤ L*q*r^2
  muError : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |muGrad x y b u v - muSlope x y b u v| ≤ L*q^2*r^2
  cubic : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |2*logPart x y b u v - curvature x y b u v - third x y b u v/3| ≤ L*q*r^4
  score : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |slope x y b u v - x*u| ≤ L*q^2*r
  poisson : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |grad x y b u v - poissonGrad x u| ≤ L*q^2*r
  cross : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |muSlope x y b u v - b*x*y*(u+v)| ≤ L*q^3*r
  transport : ∀ u v r : ℝ, |u| ≤ r → |v| ≤ r → r ≤ 1 →
    |2*(logPart x y b u v - (poissonPart x u + poissonPart y v)) -
      (curvature x y b u v - (x*u^2 + y*v^2))| ≤ L*q^2*r^3

end Dense
end ReceiverTest
