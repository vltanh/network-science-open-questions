module

public import DisjointDensity.KernelDefs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {K V : Type}

abbrev Fiber (K : Type) := K × K

def adjacency (G : Arc V) : Kernel V := fun i j => if G i j then 1 else 0

def plane [Field K] (c : K) : Arc (Fiber K) := fun p q => p.2 + q.2 - p.1 * q.1 = c

def times (a : ℝ) (H : Kernel V) : Kernel V := fun i j => a * H i j

def inflate (K : Type) [Fintype K] (H : Kernel V) : Kernel (V × K) :=
  fun p q => H p.1 q.1 / (Fintype.card K : ℝ)

def avg [Fintype V] (x : V → ℝ) := (∑ i, x i) / (Fintype.card V : ℝ)

def centered [Fintype V] (x : V → ℝ) (i : V) := x i - avg x

def regularLabels [Fintype V] (L : V → V → Finset K) (D : ℕ) :=
  (∀ i, L i i = ∅) ∧ (∀ i j, L i j = L j i) ∧ (∀ i, ∑ j, #(L i j) = D)

def multiple (L : V → V → Finset K) : Kernel V := fun i j => #(L i j)

def simpleLift [Field K] (L : V → V → Finset K) : Arc (V × Fiber K) :=
  fun p q => p.2.2 + q.2.2 - p.2.1 * q.2.1 ∈ L p.1 q.1

def Regular [Fintype V] (G : Arc V) (d : ℕ) := ∀ i, #(univ.filter (G i)) = d

end DisjointDensity
