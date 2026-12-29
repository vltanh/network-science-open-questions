module

public import BondClusters.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BondClusters

variable {V : Type}

/-- The range-two transition and Cramer determinants are the printed polynomials. See `lem:det`. -/
theorem cramer (p z : ℝ) :
    let q := 1-p
    let a := p*q^2*z
    det3 (1-a) (-a) (-q^3*z) (-a) (1-(1-q^2)*z) (-q^2*z) 0 (-p^2*z) (1-p*q*z) =
      denom p z ∧
    det3 1 (-a) (-q^3*z) 1 (1-(1-q^2)*z) (-q^2*z) 0 (-p^2*z) (1-p*q*z) = numer p z := by
  dsimp [det3,denom,numer]
  constructor <;> ring

/-- The second density coefficient is twice the probability that a specified adjacent pair forms a component. See `lem:pair`. -/
theorem pairCoeff (p : ℝ) :
    (1-p)^4 * ((-2*p+p^3) - (-4*p+4*p^2-p^3)) = 2*p*(1-p)^6 := by
  ring

end BondClusters
