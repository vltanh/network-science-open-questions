module

public import BondClusters.Inversion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BondClusters

variable {V : Type}

/-- A marked block-size law follows by grouping exact partition masses. See `thm:root`. -/
theorem rooted {E V : Type} [Fintype E] [Fintype V] [Fintype (Setoid V)]
    [LocallyFiniteOrder (Setoid V)] (p : ℝ) (U : E → Setoid V) (r : V) (n : ℕ) :
    (∑ w, if sizeAt r (joined U w) = n then mass p w else 0) =
      ∑ a : Setoid V, if sizeAt r a = n then mob p U a else 0 := by
  simp_rw [←inversion p U]
  rw [←sum_filter (p:=fun a => sizeAt r a = n)]
  unfold law
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp

/-- The boundary weight and possible root positions give the marked sum. See `thm:gaps`. -/
theorem gapSum {E A D : Type} [Fintype E] [Fintype D] [Lattice A] [BoundedOrder A]
    [LocallyFiniteOrder A] (p : ℝ) (U : D → E → A) (boundary : D → ℕ) (n : ℕ) :
    (∑ d, ∑ _r : Fin n, (1-p)^boundary d * law p (U d) ⊤) =
      n * ∑ d, (1-p)^boundary d * mob p (U d) ⊤ := by
  simp_rw [←inversion p]
  simp [mul_sum]

end BondClusters
