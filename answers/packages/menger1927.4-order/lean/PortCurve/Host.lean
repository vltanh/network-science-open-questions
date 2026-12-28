module

public import PortCurve.Blocks

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


open TopologicalSpace

/-- A compact thread diagram with the exit bounds gives a connected metrizable quotient with the required order bounds. See `thm:host`. -/
theorem host {A : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A] [Nonempty A]
    (D : Diagram A) {b : ℕ} (hb : 2 ≤ b) (deg : Degrees D b) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : A → Y), CompactSpace Y ∧ ConnectedSpace Y ∧
      TopologicalSpace.MetrizableSpace Y ∧ Continuous q ∧ Surjective q ∧
      (∀ x y, q x = q y ↔ Related D.touch x y) ∧ Admits Y b := by
  let s : Setoid A := ⟨Related D.touch, (pairing D).1⟩
  let Y := Quotient s
  let q : A → Y := Quotient.mk s
  have qm : IsQuotientMap q := isQuotientMap_quotient_mk'
  have rel : ∀ x y, q x = q y ↔ Related D.touch x y := fun _ _ => Quotient.eq
  have closed := fiber_closed D q qm rel
  have t2 : T2Space Y := fiber_t2 q qm closed
  have choose := selection D hb deg q qm.continuous closed qm.surjective rel
  have small : SecondCountableTopology Y := by
    let B : Set (Set Y) := (fun U => interior (q '' U)) '' Blocks D
    have count : B.Countable := (count_blocks D).image _
    apply IsTopologicalBasis.secondCountableTopology _ count
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨_, _, rfl⟩
      exact isOpen_interior
    · intro y O h c
      obtain ⟨U, mem, nh, sub, _⟩ := choose y O (c.mem_nhds h)
      exact ⟨_, ⟨U, mem, rfl⟩, mem_interior_iff_mem_nhds.mpr nh, interior_subset.trans sub⟩
  refine ⟨Y, inferInstance, q, inferInstance, quotient_connected D q qm rel, inferInstance,
    qm.continuous, qm.surjective, rel, Junction q, ?_⟩
  intro p O h
  obtain ⟨U, _, a⟩ := choose p O h
  exact ⟨q '' U, a⟩

end PortCurve
