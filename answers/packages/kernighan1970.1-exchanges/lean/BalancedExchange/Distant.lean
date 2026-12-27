module

public import BalancedExchange.Proximity

@[expose] public section
open Finset
namespace BalancedExchange

-- BEGIN SHARED DEFINITIONS
/-- A pairwise optimum with a better balanced target. Every strict
    improvement has a prescribed gain and quantitative lower bounds
    both on the edit distance and on the number of old labels touched. -/
def Distant {X B : Type} [DecidableEq B] [Fintype X] [Fintype B]
    (w : X → X → ℝ) (x : X → B) (n d : ℕ) : Prop :=
  Balanced x n ∧ Pairwise w x n ∧
    (∃ y : X → B, Balanced y n ∧ cut w y < cut w x) ∧
    ∀ y : X → B, Balanced y n → cut w y < cut w x →
      cut w x - cut w y = 1 ∧
      min (Fintype.card B * n) (d*n^2) ≤ 48 * edits x y ∧
      min (Fintype.card B) (d*n^2) ≤ 48 * changed x y

/-- A metric example with at most d exceptions leaving an ultrametric. -/
def FarExample (k n d : ℕ) : Prop :=
  ∃ (V E B : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype B)
    (_ : DecidableEq B) (w : V ⊕ E → V ⊕ E → ℝ) (x : V ⊕ E → B),
    Fintype.card B = k ∧ Fintype.card E ≤ d ∧ MetricMatrix w ∧
    FourPoint (fun u v : V => w (.inl u) (.inl v)) ∧
    StrongTriangle (fun u v : V => w (.inl u) (.inl v)) ∧ Distant w x n d
-- END SHARED DEFINITIONS

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}

omit [DecidableEq V] [DecidableEq E] in
theorem far_of_symmetric {d k : ℕ} {w : V ⊕ E → V ⊕ E → ℝ}
    (size : Fintype.card B = k) (budget : Fintype.card E ≤ d)
    (sym : ∀ u v, w u v = w v u) (four : FourPoint (fun u v : V => w (.inl u) (.inl v)))
    (strong : StrongTriangle (fun u v : V => w (.inl u) (.inl v))) (far : Distant w x n d) :
    FarExample k n d := by
  classical
  obtain ⟨D, met⟩ := metric_lift sym
  refine ⟨V, E, B, inferInstance, inferInstance, inferInstance, inferInstance, lifted w D, x,
    size, budget, met, ?_, ?_, ?_⟩
  · have eq : (fun u v : V => lifted w D (.inl u) (.inl v)) =
        lifted (fun u v : V => w (.inl u) (.inl v)) D := by funext u v; simp [lifted]
    rw [eq]
    exact lifted_four four D
  · have eq : (fun u v : V => lifted w D (.inl u) (.inl v)) =
        lifted (fun u v : V => w (.inl u) (.inl v)) D := by funext u v; simp [lifted]
    rw [eq]
    exact lifted_strong strong D
  obtain ⟨hx, pair, ⟨y, hy, gain⟩, bound⟩ := far
  refine ⟨hx, fun t ht ch => ?_, ⟨y, hy, ?_⟩, fun z hz better => ?_⟩
  · linarith [lift_invariant w hx ht D, pair t ht ch]
  · linarith [lift_invariant w hx hy D]
  · have eq := lift_invariant w hx hz D
    rw [eq]
    exact bound z hz (by linarith)

end BalancedExchange
