module

public import PercolationEndpoint.Defs
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace PercolationEndpoint

def advance (x : ℤ) (n : ℕ) : LineWalk x n :=
  ⟨fun i ↦ x + i.val, by simp, by
    intro i j eq
    exact Fin.ext (Nat.cast_injective (add_left_cancel eq)), by
    intro i
    simp [Fin.val_succ, add_assoc]⟩

/-- Each walk is forced by its start and its length. -/
theorem unique_line (x : ℤ) (n : ℕ) : ∃! _f : LineWalk x n, True := by
  refine ⟨advance x n, trivial, ?_⟩
  intro f _
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => simpa [advance] using f.property.1
  | succ i ih =>
    rw [f.property.2.2 i, ih, (advance x n).property.2.2 i]

/-- Every nonnegative displacement is wet when all forward bonds are open. -/
theorem wet_line (x : ℤ) :
    WetLine x (fun _ ↦ True) = Set.range (fun n : ℕ ↦ x + n) := by
  ext y
  constructor
  · rintro ⟨n, f, rfl, _⟩
    have hf := (unique_line x n).unique (y₁ := f) (y₂ := advance x n) trivial trivial
    exact ⟨n, by rw [hf]; rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, advance x n, rfl, fun _ ↦ trivial⟩

theorem infinite_line (x : ℤ) : (WetLine x (fun _ ↦ True)).Infinite := by
  rw [wet_line]
  exact Set.infinite_range_of_injective fun _ _ eq ↦ Nat.cast_injective (add_left_cancel eq)

end PercolationEndpoint
