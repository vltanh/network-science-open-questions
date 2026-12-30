module

public import MayerRatios.Insertion
public import MayerRatios.ProfileSites

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Admissible occupied labels contain all nonleaves. -/
def occupied (t : Tree ι) (n : ℕ) : Finset (Finset ι) :=
  (univ.powersetCard n).filter (fun S => t.leavesᶜ ⊆ S)

/-- Total integrated weight for a given retained size, before summing over the enlarged tree. -/
def face (t : Tree ι) (f g : Space d → ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ occupied t n, ∫ z, ∏ i ∈ S, ∏ j ∈ S, Profile.choice t f g z i j ∂Tree.sample ι f

/-- A conflict is forbidden exactly when both its endpoints are retained. -/
def clean (E : Finset (ι × ι)) (S : Finset ι) : Prop := ∀ i ∈ S, ∀ j ∈ S, (i,j) ∉ E

def count (t : Tree ι) (E : Finset (ι × ι)) (n : ℕ) : ℝ :=
  ∑ S ∈ occupied t n, if clean E S then (1:ℝ) else 0

/-- A branch with k forced labels and m free labels. -/
def block (b : ℕ × ℕ) (n : ℕ) : ℝ :=
  if b.1 ≤ n then ((b.2.choose (n-b.1)) : ℝ) else 0

def box (N : ℕ) := (range (N+1)) ×ˢ (range (N+1))

/-- Support after splitting on conflicts and truncating the number of free labels. -/
def valid (N L : ℕ) (b : ℕ × ℕ) : Prop :=
  b.1 + b.2 ≤ N ∧ b.2 ≤ b.1 + 1 ∧
    (b.1 ≤ b.2 ∨ L + 2*b.1 + b.2 ≤ 2*N)

end
end MayerRatios.Ghost
