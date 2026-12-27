module

public import BalancedBlocks.Generation

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

/-- The templates generate exactly the balanced networks with a cycle. See `thm:classification`. -/
theorem classification (G : Net V E) [Nonempty V] [Nonempty E] (h : G.Connected) :
    G.Balanced ↔ G.cycles = ⊥ ∨
    ∃ (k : ℕ) (Z : Submodule ℝ (Fin k → ℝ)) (w : Fin k → ℝ),
      k ≤ (finrank ℝ G.cycles) ^ 2 ∧ finrank ℝ Z = finrank ℝ G.cycles ∧
      Template Z ∧ Shape Z w ∧ Produced G Z w := by
  constructor
  · intro hb
    by_cases trivial : G.cycles = ⊥
    · exact Or.inl trivial
    obtain ⟨k, Z, a, s, T, D, _⟩ := compression G h (balanced_active G h hb trivial)
    obtain ⟨t, pos, shape⟩ := D.extract_shape h T hb
    have bound : k ≤ (finrank ℝ G.cycles) ^ 2 := by
      simpa [D.rank h] using size_bound Z T
    exact Or.inr ⟨k, Z, _, bound, D.rank h, T, shape, a, s, D, t, pos, fun _ => rfl⟩
  · rintro (zero | ⟨k, Z, w, _, _, T, hw, a, s, D, prop⟩)
    · obtain ⟨P, p, _⟩ := walk_projection G h
      have vanish (e : E) : P e = 0 := by
        have mem := (p e).1
        rw [zero] at mem
        exact mem
      exact (balanced_response G h p).mpr fun e f => by rw [vanish e, vanish f]; rfl
    · exact (generation G h Z T w hw a s D).mpr prop

end BalancedBlocks
