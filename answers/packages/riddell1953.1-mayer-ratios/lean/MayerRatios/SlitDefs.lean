module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Complex

/-- Endpoint of the narrow interval of allowed distances. -/
def opening (L : ℝ) := 3 * (1 + Real.exp (-L) / L)

/-- The reciprocal activity, up to the constant scale L exp(2L) / 3. -/
def tilt (L : ℝ) (w : ℂ) :=
  (L:ℂ) * exp (2*L) / (L+w) *
    (exp (-(L+w)) + exp (-2*(L+w)) - exp (-(opening L : ℂ) / 3 * (L+w)))

def leading (w : ℂ) := exp (-w) + exp (-2*w)

def correction (w : ℂ) := -w * exp (-2*w)

def inverseActivity (L : ℝ) (w : ℂ) :=
  (L:ℂ) * exp (2*L) / (3*tilt L w)

def domain := {z : ℂ | 0 < z.im ∨ 0 < z.re}

def vertical (x : ℝ) (y : ℝ) : ℂ := x + y*I
def horizontal (x : ℝ) : ℂ := vertical x Real.pi

def arc : Set ℂ :=
  vertical 2 '' Set.Icc 0 Real.pi ∪ horizontal '' Set.Icc (-2) 2 ∪
    vertical (-2) '' Set.Icc (5*Real.pi/6) Real.pi

end
end MayerRatios.Slit
