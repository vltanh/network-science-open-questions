module

public import FixedEdges.Roots

/-! Rate and curvature for a component with prescribed size and excess. -/

@[expose] public noncomputable section
open Real
namespace FixedEdges

/-- The connected-graph rate at average degree a and auxiliary root q. -/
def rate (a q : ℝ) : ℝ :=
  a/2 * log ((1-q)/(1+q)) - q * log q / (1-q) - log (1-q)

/-- The exponent for a distinguished component, where x is the fraction
of labels and y is the number of its edges divided by n. -/
def exponent (d x y q : ℝ) : ℝ :=
  let z := d/2
  (-x)*log x - (1-x)*log (1-x) + z*log z - y*log y - (z-y)*log (z-y) +
    2*y*log x + 2*(z-y)*log (1-x) - x*rate (2*y/x) q

/-- Entries of the negative Hessian in size and excess coordinates. -/
def j₁₁ (d q : ℝ) : ℝ :=
  let a := d*(1+q)
  let t := d*q
  let f := q/((1+q)*(1+q-2*t))
  (a-3+2/a+(a-2)^2*f)/(1-q) + (t-3+2/t)/q

def j₁₂ (d q : ℝ) : ℝ :=
  let a := d*(1+q)
  let t := d*q
  let f := q/((1+q)*(1+q-2*t))
  (-2+2/a+(4-2*a)*f)/(1-q) + (-2+2/t)/q

def j₂₂ (d q : ℝ) : ℝ :=
  let a := d*(1+q)
  let t := d*q
  let f := q/((1+q)*(1+q-2*t))
  (2/a+4*f)/(1-q) + 2/(t*q)

/-- The proposed covariance entries per vertex. -/
def v₁₁ (d q : ℝ) : ℝ :=
  q*(1-q)*(1-2*(d*q)*(1-q))/(1-d*q)^2

def v₁₂ (d q : ℝ) : ℝ :=
  q*(1-q)*(d*q*(2-q)-1)/(1-d*q)

def v₂₂ (d q : ℝ) : ℝ :=
  q*(1-q)*(2-d*q*(3-q))/2

/-- Normalization factor squared after removal of the lattice and Gaussian constants. -/
def normalizer (d q : ℝ) : ℝ :=
  2*(1-d*q)^2/(d*(1-q)^2*q^3*(1+q-2*(d*q)))

end FixedEdges
