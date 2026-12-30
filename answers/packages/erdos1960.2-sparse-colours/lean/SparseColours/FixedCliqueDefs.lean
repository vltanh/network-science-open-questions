module

public import SparseColours.FixedDefs
public import SparseColours.VectorDefs

/-! The structure of the core conditional on a very early failure. -/

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V]

/-- In a simple graph the indicated vertex sets are complete, and the
total edge count precludes any other edges inside the core. -/
def cliques (q u : ℕ) (S : Finset V) (x : Multiset (Pair V)) : Prop :=
  ∃ F : Finset (Finset V), F.card = u ∧ F.biUnion id = S ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
    (∀ A ∈ F, A.card = q+1 ∧ (insideSet A x).card = (q+1).choose 2) ∧
    (insideSet S x).card = u * (q+1).choose 2

/-- The core has minimum excess and, in the specified cases, consists of cliques. -/
def typicalCore (q : ℕ) [NeZero q] (u : ℕ) (x : Multiset (Pair V)) : Prop :=
  coreExcess q x = leastExcess q u ∧ ((q = 3 ∨ u = 1) → cliques q u (core q x) x)

/-- The leading exponent in the clique cases and the error probability
conditional on failure, uniformly on compact intervals of positive density. -/
structure CoreLaw : Prop where
  proper (q : ℕ) [NeZero q] (hq : 3 ≤ q) : leastExcess q 1 = paletteExcess q
  three (u : ℕ) (hu : 1 ≤ u) : leastExcess 3 u = 2*u
  classify (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u)
      (h : q = 3 ∨ u = 1) {V : Type} [Fintype V] (x : Multiset (Pair V))
      (hs : (x.map (fun e => ({e.val.1,e.val.2} : Finset V))).Nodup)
      (hf : u ≤ opt q x) (he : coreExcess q x = leastExcess q u) : cliques q u (core q x) x
  conditional (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d*n ≤ m → 8*m ≤ n →
      let P := failureProb (Fin n) q (u-1) m
      let bad := avg (fun ω : Fresh (Fin n) m =>
        if u ≤ opt q (edgeBag ω) ∧ ¬ typicalCore q u (edgeBag ω) then (1:ℝ) else 0)
      0 < P ∧ bad / P ≤ C/n

end SparseColours.Fixed
