module

public import DisjointDensity.KernelDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

/-- A cut counts a unit edge if its endpoints have different bits. -/
def sepBit (u v : Bool) : ℕ := if u = v then 0 else 1

def bestBit (f : Bool → ℕ) := max (f false) (f true)

def forkCost (a b c d : Bool) := bestBit fun i =>
  sepBit i b + sepBit i c + sepBit i d + bestBit fun j => sepBit i j + sepBit j a

def fourCost (a b c d : Bool) :=
  forkCost a b c d + forkCost b a c d + forkCost c a b d + forkCost d a b c

def parityCost (r a b c : Bool) :=
  if r then bestBit fun d => fourCost a b c d + 2 * sepBit d false
  else fourCost a b c false

end DisjointDensity
