module

public import PortCurve.Trim

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


variable {A : Type} [TopologicalSpace A]

theorem Diagram.less (D : Diagram A) (x : A) {n m : ℕ} (l : n ≤ m) :
    D.cell m x ⊆ D.cell n x :=
  (show Antitone (fun k => D.cell k x) from antitone_nat_of_succ_le (fun k => D.refine k x)) l

theorem Diagram.close (D : Diagram A) {n : ℕ} {x y : A}
    (e : y ∈ D.cell n x) : D.touch n x y :=
  D.respects n x y y y e (D.center n y) (D.refl n y)

theorem Diagram.equal (D : Diagram A) [T2Space A] (x y : A)
    (h : ∀ n, y ∈ D.cell n x) : x = y := by
  by_contra ne
  obtain ⟨n, i⟩ := D.basis x {y}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds ne)
  exact i (h n) rfl

theorem relation_closed (D : Diagram A) :
    IsClosed {p : A × A | Related D.touch p.1 p.2} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ h
  obtain ⟨n, bad⟩ := not_forall.mp (show ¬ ∀ n, D.touch n x y from h)
  refine ⟨D.cell n x ×ˢ D.cell n y, ?_, (D.clopen n x).isOpen.prod (D.clopen n y).isOpen,
    D.center n x, D.center n y⟩
  exact fun z hz t => bad (D.respects n x y z.1 z.2 hz.1 hz.2 (t n))

/-- The relation on threads is an equivalence relation with at most two representatives per class. See `lem:pairing`. -/
theorem pairing {A : Type} [TopologicalSpace A] [T2Space A] (D : Diagram A) :
    Equivalence (Related D.touch) ∧
      ∀ x y z, Related D.touch x y → Related D.touch x z → x = y ∨ x = z ∨ y = z := by
  have refl : ∀ x, Related D.touch x x := fun x n => D.refl n x
  have symm : ∀ {x y}, Related D.touch x y → Related D.touch y x := fun {_ _} h n => D.symm n _ _ (h n)
  have two : ∀ x y z, Related D.touch x y → Related D.touch x z → x = y ∨ x = z ∨ y = z := by
    intro x y z a b
    by_contra! ne
    obtain ⟨i, u⟩ := not_forall.mp (mt (D.equal x y) ne.1)
    obtain ⟨j, v⟩ := not_forall.mp (mt (D.equal x z) ne.2.1)
    obtain ⟨k, w⟩ := not_forall.mp (mt (D.equal y z) ne.2.2)
    let n := i + j + k
    rcases D.step n x y z (a _) (b _) with p | p | p
    · exact u (D.less _ (by unfold n; omega) p)
    · exact v (D.less _ (by unfold n; omega) p)
    · exact w (D.less _ (by unfold n; omega) p)
  refine ⟨⟨refl, symm, ?_⟩, two⟩
  intro x y z a b
  rcases two y x z (symm a) b with h | h | h
  · exact h ▸ b
  · exact h ▸ a
  · exact h ▸ refl x

end PortCurve
