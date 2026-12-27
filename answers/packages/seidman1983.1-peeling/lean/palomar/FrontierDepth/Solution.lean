module

public import FrontierDepth.Paths

public section
open Finset
open FrontierDepth

namespace FrontierDepthChallenge

theorem comparison {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {s : A → ℕ}
    {k : ℕ} {b : Bool} {G : SimpleGraph V} {f : A → V} (h : Occurs H s k b G f) :
    weighted H s k = ∅ ∧
    (∀ r x, x ∈ survivors H s k b r → f x ∈ survivors G 0 k false r) ∧
    duration H s k b ≤ rounds G k := by
  exact FrontierDepth.comparison h

theorem optimum {A : Type} [Fintype A] (H : SimpleGraph A) (s : A → ℕ) (k : ℕ)
    (b : Bool) (hs : ∀ x, 0 < s x) (w : weighted H s k = ∅) :
    Sharp H s k b (duration H s k b) := by
  exact FrontierDepth.optimum H s k b hs w

theorem pathImpossible {V : Type} [Fintype V] (k q t : ℕ) (b : Bool)
    (G : SimpleGraph V) (f : Fin (t + 1) → V)
    (h : k ≤ q ∨ (0 < t ∧ k ≤ q + 1)) : ¬ Occurs (line t) (fun _ ↦ q) k b G f := by
  exact FrontierDepth.pathImpossible k q t b G f h

theorem pathOptimum (k q t : ℕ) (b : Bool) (hq : 0 < q)
    (feasible : q < k) (long : 0 < t → q + 1 < k) :
    Sharp (line t) (fun _ ↦ q) k b (pathValue k q t b) := by
  exact FrontierDepth.pathOptimum k q t b hq feasible long

theorem higher (k t : ℕ) (b : Bool) (hk : 4 ≤ k) :
    Sharp (line t) (fun _ ↦ 1) k b (if b then 1 else 0) := by
  exact FrontierDepth.higher k t b hk

theorem supported (k t : ℕ) (b : Bool) (hk : 3 ≤ k) (ht : 0 < t) :
    Sharp (line t) (fun _ ↦ k - 2) k b (t / 2 + 1) := by
  exact FrontierDepth.supported k t b hk ht

end FrontierDepthChallenge
