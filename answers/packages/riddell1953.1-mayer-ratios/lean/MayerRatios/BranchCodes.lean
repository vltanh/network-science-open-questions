module

public import MayerRatios.Graft
public import MayerRatios.Initial

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

/-- A tree with a mark that may be its root. -/
abbrev Pointed (ι : Type) := Tree ι × Option ι

abbrev Stem (ι : Type) [Fintype ι] := {_i : ι // Fintype.card ι = 1}

abbrev Twins (ι : Type) [Fintype ι] :=
  {p : ι × ι // p.1 ≠ p.2 ∧ Fintype.card ι = 2}

/-- A stem carrying a marked subtree at its only child. -/
abbrev Single (ι : Type) [Fintype ι] :=
  Σ U : Finset ι, Pointed (Branch U) × Stem (Trunk U)

/-- Two ordered children, with a marked subtree at the second. -/
abbrev Right (ι : Type) [Fintype ι] :=
  Σ U : Finset ι, Pointed (Branch U) × Twins (Trunk U)

/-- Two ordered children, each carrying a marked subtree. -/
abbrev Double (ι : Type) [Fintype ι] :=
  Σ U : Finset ι, Pointed (Branch U) × Right (Trunk U)

abbrev Arms (ι : Type) [Fintype ι] := Single ι ⊕ Single ι ⊕ Double ι

/-- The branches leading to the marks and the remaining tree with the fork marked. -/
abbrev Plan (ι : Type) [Fintype ι] :=
  Σ U : Finset ι, Arms (Branch U) × Pointed (Trunk U)

abbrev Output (ι : Type) := Tree ι × Option ι × Option ι

variable [Fintype ι]

scoped instance finiteStem : Fintype (Stem ι) := by unfold Stem; infer_instance

scoped instance finiteTwins : Fintype (Twins ι) := by unfold Twins; infer_instance

scoped instance finiteSingle : Fintype (Single ι) := by unfold Single; infer_instance

scoped instance finiteRight : Fintype (Right ι) := by unfold Right; infer_instance

scoped instance finiteDouble : Fintype (Double ι) := by unfold Double; infer_instance

scoped instance finiteArms : Fintype (Arms ι) := by unfold Arms; infer_instance

scoped instance finitePlan : Fintype (Plan ι) := by unfold Plan; infer_instance

def stemTree (p : Single ι) : Tree ι :=
  glue p.1 p.2.1.1 (rootStar _) (some p.2.2.val)

def stemMark (p : Single ι) : Option ι :=
  Graft.attach p.1 (some p.2.2.val) p.2.1.2

def rightTree (p : Right ι) : Tree ι :=
  glue p.1 p.2.1.1 (rootStar _) (some p.2.2.val.2)

def rightMark (p : Right ι) : Option ι :=
  Graft.attach p.1 (some p.2.2.val.2) p.2.1.2

def leftSite (p : Right ι) : ι := p.2.2.val.1.val

def doubleTree (p : Double ι) : Tree ι :=
  glue p.1 p.2.1.1 (rightTree p.2.2) (some (leftSite p.2.2))

def leftMark (p : Double ι) : Option ι :=
  Graft.attach p.1 (some (leftSite p.2.2)) p.2.1.2

def otherMark (p : Double ι) : Option ι :=
  (rightMark p.2.2).map Subtype.val

def unfoldArms : Arms ι → Output ι
  | .inl p => (stemTree p, stemMark p, none)
  | .inr (.inl p) => (stemTree p, none, stemMark p)
  | .inr (.inr p) => (doubleTree p, leftMark p, otherMark p)

def reconstruct (p : Plan ι) : Output ι :=
  let a := unfoldArms p.2.1
  (glue p.1 a.1 p.2.2.1 p.2.2.2,
    Graft.attach p.1 p.2.2.2 a.2.1, Graft.attach p.1 p.2.2.2 a.2.2)

def starMass (f : Space d → ℝ) := 2 * (rooted f 2 - 1)

def pointCost (f : Space d → ℝ) (p : Pointed ι) := p.1.integralWeight f

def stemCost (f : Space d → ℝ) (p : Single ι) := pointCost f p.2.1

def rightCost (f : Space d → ℝ) (p : Right ι) := pointCost f p.2.1 * starMass f

def doubleCost (f : Space d → ℝ) (p : Double ι) := pointCost f p.2.1 * rightCost f p.2.2

def armCost (f : Space d → ℝ) : Arms ι → ℝ
  | .inl p => stemCost f p
  | .inr (.inl p) => stemCost f p
  | .inr (.inr p) => doubleCost f p

def planCost (f : Space d → ℝ) (p : Plan ι) := armCost f p.2.1 * pointCost f p.2.2

end
end MayerRatios.Fork
