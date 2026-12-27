module

public import BalancedBlocks.Wheel

public section
open Finset
open BalancedBlocks Module Filter
open scoped Classical Topology

namespace BalancedBlocksChallenge

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

theorem hit_limit (G : Net V E) (h : G.Connected) (t x : V) :
    Tendsto (fun n => G.stopped t n x) atTop (𝓝 (G.hit t x)) := by
  exact BalancedBlocks.hit_limit G h t x

theorem walk_projection (G : Net V E) [Nonempty E] (h : G.Connected) :
    ∃ P, Response G.cycles (fun _ => 1) P ∧
    ∀ e, G.commute e = 2 * (Fintype.card E : ℝ) * (1 - P e e) := by
  exact BalancedBlocks.walk_projection G h

theorem rank_formula (G : Net V E) [Nonempty V] (h : G.Connected) :
    Fintype.card E + 1 = Fintype.card V + finrank ℝ G.cycles := by
  exact BalancedBlocks.rank_formula G h

theorem isolation (G : Net V E) (e : E) (he : ∃ z ∈ G.cycles, z e ≠ 0) :
    ∃ u ∈ G.cycles, ∃ v ∈ G.cycles, ∀ f,
      u f * v f = if G.signature f = G.signature e then 1 else 0 := by
  exact BalancedBlocks.isolation G e he

theorem compression (G : Net V E) [Nonempty V] (h : G.Connected)
    (active : ∀ e, ∃ z ∈ G.cycles, z e ≠ 0) :
    ∃ (k : ℕ) (Z : Submodule ℝ (Fin k → ℝ)) (a : E → Fin k) (s : E → ℝ),
      Template Z ∧ Drawing G Z a s ∧ ∀ e f, a e = a f ↔ G.signature e = G.signature f := by
  exact BalancedBlocks.compression G h active

theorem shape_unique (Z : Submodule ℝ (C → ℝ)) (T : Template Z) (w y : C → ℝ)
    (hw : Shape Z w) (hy : Shape Z y) : w = y := by
  exact BalancedBlocks.shape_unique Z T w y hw hy

theorem size_bound (Z : Submodule ℝ (C → ℝ)) (T : Template Z) :
    Fintype.card C ≤ (finrank ℝ Z) ^ 2 := by
  exact BalancedBlocks.size_bound Z T

theorem finite_menu (C : Type) [Fintype C] :
    {p : Submodule ℝ (C → ℝ) × (C → ℝ) | Template p.1 ∧ Shape p.1 p.2}.Finite := by
  exact BalancedBlocks.finite_menu C

theorem generation (G : Net V E) [Nonempty V] [Nonempty E] (h : G.Connected)
    (Z : Submodule ℝ (C → ℝ)) (T : Template Z) (w : C → ℝ) (hw : Shape Z w)
    (a : E → C) (s : E → ℝ) (D : Drawing G Z a s) :
    G.Balanced ↔ ∃ t : ℝ, 0 < t ∧ ∀ i, w i = t * mass a i := by
  exact BalancedBlocks.generation G h Z T w hw a s D

theorem classification (G : Net V E) [Nonempty V] [Nonempty E] (h : G.Connected) :
    G.Balanced ↔ G.cycles = ⊥ ∨
    ∃ (k : ℕ) (Z : Submodule ℝ (Fin k → ℝ)) (w : Fin k → ℝ),
      k ≤ (finrank ℝ G.cycles) ^ 2 ∧ finrank ℝ Z = finrank ℝ G.cycles ∧
      Template Z ∧ Shape Z w ∧ Produced G Z w := by
  exact BalancedBlocks.classification G h

theorem wheel_obstruction (G : Net V E) [Nonempty V] [Nonempty E] (h : G.Connected)
    (σ : Equiv.Perm C) (orbit : ∀ i j : C, ∃ k : ℕ, (⇑σ)^[k] i = j)
    (next : ∀ i, σ i ≠ i) (second : ∀ i, σ (σ i) ≠ i)
    (third : ∀ i, σ (σ (σ i)) ≠ i) (Z : Submodule ℝ ((Bool × C) → ℝ))
    (pattern : ∀ z, z ∈ Z ↔ ∀ i, z (true, i) = z (false, i) - z (false, σ i))
    (a : E → Bool × C) (s : E → ℝ) (D : Drawing G Z a s) : ¬ G.Balanced := by
  exact BalancedBlocks.wheel_obstruction G h σ orbit next second third Z pattern a s D

end BalancedBlocksChallenge
