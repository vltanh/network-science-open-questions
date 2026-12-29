module

public import SiteClusters.Outbreak

public section
open Finset PowerSeries
open scoped PowerSeries
open SiteClusters
open scoped Classical

namespace SiteClustersChallenge

theorem atZero (T F : ℝ⟦X⟧) (hT : constantCoeff T = 0) :
    coeff 0 (F.subst T) = coeff 0 F := by
  exact SiteClusters.atZero T F hT

theorem peel (T R G : ℝ⟦X⟧) (a : ℝ) (h : T = X * R.subst T) (n : ℕ) :
    coeff (n+1) ((X*G+C a).subst T) = coeff n ((G*R).subst T) := by
  exact SiteClusters.peel T R G a h n

theorem step (G R : ℝ⟦X⟧) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) ((G + X * derivative G) * R^(n+2)) =
      ((n : ℝ)+2) * coeff n (derivative (G*R) * R^(n+1)) := by
  exact SiteClusters.step G R n

theorem lagrange (T R F : ℝ⟦X⟧) (h : T = X * R.subst T) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) (F.subst T) = coeff n (derivative F * R^(n+1)) := by
  exact SiteClusters.lagrange T R F h n

theorem primitive (s : ℝ) : derivative (prim s) = scaled s := by
  exact SiteClusters.primitive s

theorem powers (F : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0) (m : ℕ) :
    (kernel F c s)^m = C (c^m) * (scaled (m*s)).subst F := by
  exact SiteClusters.powers F c s hf m

theorem compound (F T : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0)
    (h : T = X * (kernel F c s).subst T) (n : ℕ) :
    coeff (n+1) (F.subst T) = c^(n+1) * coeff (n+1) ((prim ((n+1 : ℕ)*s)).subst F) := by
  exact SiteClusters.compound F T c s hf h n

theorem convolution (a q : ℝ) (n j : ℕ) :
    coeff n ((base a q)^(j+1)) =
      if j+1 ≤ n then a^(j+1) * q^(n-(j+1)) * (Nat.choose (n+j) (n-(j+1)) : ℝ) else 0 := by
  exact SiteClusters.convolution a q n j

theorem summation (a q s : ℝ) (n : ℕ) :
    coeff n ((prim (n*s)).subst (base a q)) = ∑ j ∈ range n, term a q s n j := by
  exact SiteClusters.summation a q s n

theorem distribution (p q s : ℝ) (H : ℝ⟦X⟧) (h : equation p q s H) (n : ℕ) :
    coeff n H = siteMass p q s n := by
  exact SiteClusters.distribution p q s H h n

end SiteClustersChallenge
