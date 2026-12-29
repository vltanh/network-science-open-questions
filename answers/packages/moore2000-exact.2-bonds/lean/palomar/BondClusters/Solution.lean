module

public import BondClusters.Graph

public section
open Finset
open BondClusters
open scoped Classical

namespace BondClustersChallenge

theorem normalized {E : Type} [Fintype E] (p : ℝ) :
    (∑ w : E → Bool, mass p w) = 1 := by
  exact BondClusters.normalized p

theorem cumulative {E A : Type} [Fintype E] [SemilatticeSup A] [OrderBot A]
    (p : ℝ) (U : E → A) (a : A) :
    (∑ w, if joined U w ≤ a then mass p w else 0) = (1-p)^cuts U a := by
  exact BondClusters.cumulative p U a

theorem inversion {E A : Type} [Fintype E] [SemilatticeSup A] [OrderBot A]
    [LocallyFiniteOrder A] (p : ℝ) (U : E → A) (a : A) :
    law p U a = mob p U a := by
  exact BondClusters.inversion p U a

theorem rooted {E V : Type} [Fintype E] [Fintype V] [Fintype (Setoid V)]
    [LocallyFiniteOrder (Setoid V)] (p : ℝ) (U : E → Setoid V) (r : V) (n : ℕ) :
    (∑ w, if sizeAt r (joined U w) = n then mass p w else 0) =
      ∑ a : Setoid V, if sizeAt r a = n then mob p U a else 0 := by
  exact BondClusters.rooted p U r n

theorem gapSum {E A D : Type} [Fintype E] [Fintype D] [Lattice A] [BoundedOrder A]
    [LocallyFiniteOrder A] (p : ℝ) (U : D → E → A) (boundary : D → ℕ) (n : ℕ) :
    (∑ d, ∑ _r : Fin n, (1-p)^boundary d * law p (U d) ⊤) =
      n * ∑ d, (1-p)^boundary d * mob p (U d) ⊤ := by
  exact BondClusters.gapSum p U boundary n

theorem costs (k n e m : ℕ) (he : e ≤ k*n) (hm : m ≤ k) :
    2*k*(n+1) - 2*(e+m) = (2*k*n - 2*e) + (2*k - 2*m) := by
  exact BondClusters.costs k n e m he hm

theorem lineCut {D : Type} [Fintype D] (g : D → ℕ) (k : ℕ)
    (h : Fintype.card D * k < ∑ i, g i) : ∃ i, k < g i := by
  exact BondClusters.lineCut g k h

theorem exactCut {D : Type} [Fintype D] (g : D → ℕ) (k : ℕ)
    (he : (∑ i, g i) = Fintype.card D * k) (h : ∀ i, g i ≤ k) : ∀ i, g i = k := by
  exact BondClusters.exactCut g k he h

theorem wrap (p : ℝ) (n b : ℕ) :
    (1-p)^b * (p^(n+1) + (n+1:ℝ) * p^n * (1-p)) -
      (n+1:ℝ) * p^n * (1-p)^(b+2) =
      (1 + (n+1:ℝ)*(1-p)) * p^(n+1) * (1-p)^b := by
  exact BondClusters.wrap p n b

theorem cramer (p z : ℝ) :
    let q := 1-p
    let a := p*q^2*z
    det3 (1-a) (-a) (-q^3*z) (-a) (1-(1-q^2)*z) (-q^2*z) 0 (-p^2*z) (1-p*q*z) =
      denom p z ∧
    det3 1 (-a) (-q^3*z) 1 (1-(1-q^2)*z) (-q^2*z) 0 (-p^2*z) (1-p*q*z) = numer p z := by
  exact BondClusters.cramer p z

theorem pairCoeff (p : ℝ) :
    (1-p)^4 * ((-2*p+p^3) - (-4*p+4*p^2-p^3)) = 2*p*(1-p)^6 := by
  exact BondClusters.pairCoeff p

theorem tie_le {V : Type} (e : V × V) (a : Setoid V) :
    tie e ≤ a ↔ a e.1 e.2 := by
  exact BondClusters.tie_le e a

theorem generated {V E : Type} [Fintype E] (e : E → V × V) (w : E → Bool) :
    joined (fun i => tie (e i)) w = clusters e w := by
  exact BondClusters.generated e w

theorem graph {E V : Type} [Fintype E] [Fintype V] [Fintype (Setoid V)]
    [LocallyFiniteOrder (Setoid V)] (p : ℝ) (e : E → V × V) (r : V) (n : ℕ) :
    (∑ w, if sizeAt r (clusters e w) = n then mass p w else 0) =
      ∑ a : Setoid V, if sizeAt r a = n then
        ∑ b ∈ Icc ⊥ a, IncidenceAlgebra.mu ℝ b a * (1-p)^cross e b else 0 := by
  exact BondClusters.graph p e r n

end BondClustersChallenge
