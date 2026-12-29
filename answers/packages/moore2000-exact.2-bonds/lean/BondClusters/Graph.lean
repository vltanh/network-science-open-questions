module

public import BondClusters.RangeTwo

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BondClusters

variable {V : Type}

private theorem extend {r : V → V → Prop} {a : Setoid V}
    (h : ∀ x y, r x y → a x y) : Relation.EqvGen.setoid r ≤ a := by
  intro x y hxy
  change Relation.EqvGen r x y at hxy
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl x => exact a.refl x
  | symm _ _ _ ih => exact a.symm ih
  | trans _ _ _ _ _ h₁ h₂ => exact a.trans h₁ h₂

/-- An edge partition refines a partition exactly when its ends lie together. See `lem:tie`. -/
theorem tie_le {V : Type} (e : V × V) (a : Setoid V) :
    tie e ≤ a ↔ a e.1 e.2 := by
  constructor
  · exact fun h => h (Relation.EqvGen.rel _ _ ⟨rfl,rfl⟩)
  intro h
  exact extend (by intro x y hxy;rw [hxy.1,hxy.2];exact h)

/-- Joining the edge partitions of open edges gives connectivity. See `lem:components`. -/
theorem generated {V E : Type} [Fintype E] (e : E → V × V) (w : E → Bool) :
    joined (fun i => tie (e i)) w = clusters e w := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i _
    split
    · next hi =>
      exact (tie_le _ _).mpr (Relation.EqvGen.rel _ _ ⟨i,hi,rfl,rfl⟩)
    exact bot_le
  apply extend
  rintro _ _ ⟨i,hi,rfl,rfl⟩
  apply (tie_le (e i) _).mp
  have hh := le_sup (s := univ) (f := fun i => if w i then tie (e i) else ⊥) (mem_univ i)
  rwa [ite_eq_left hi] at hh

/-- The root size distribution on a finite graph is a sum of powers over nested partitions. See `thm:graph`. -/
theorem graph {E V : Type} [Fintype E] [Fintype V] [Fintype (Setoid V)]
    [LocallyFiniteOrder (Setoid V)] (p : ℝ) (e : E → V × V) (r : V) (n : ℕ) :
    (∑ w, if sizeAt r (clusters e w) = n then mass p w else 0) =
      ∑ a : Setoid V, if sizeAt r a = n then
        ∑ b ∈ Icc ⊥ a, IncidenceAlgebra.mu ℝ b a * (1-p)^cross e b else 0 := by
  have hc (b : Setoid V) : cuts (fun i => tie (e i)) b = cross e b := by
    simp [cuts,cross,tie_le]
  have hs := rooted p (fun i => tie (e i)) r n
  simp_rw [generated e,mob,hc] at hs
  exact hs

end BondClusters
