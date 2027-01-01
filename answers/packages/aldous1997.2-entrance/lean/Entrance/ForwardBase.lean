module

public import Entrance.ExpLaw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

variable {n k : ℕ}

structure RegularPath (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  start : f 0 = 0
  grows : Tendsto f atTop atTop
  spread : ∀ r : ℝ, 0 < r → Tendsto (fun u => f (u+r) - f u) atTop atTop
  interior : ∀ a b : ℝ, 0 ≤ a → a < b → running f a = running f b →
    ∀ u ∈ Set.Ioo a b, f u < running f a

def sorted (z : Fin n → ℝ) : MassSpace :=
  ∑ i : Fin n, lp.single (E := fun _ : ℕ => ℝ) 2 i.val (ranked z i.val)

def step (y : Fin k → ℝ) (i : Fin k) :=
  y i - if h : 0 < i.val then y ⟨i.val-1,by omega⟩ else 0

def levels (T : ℝ) (k : ℕ) (i : Fin k) := (i.val+1:ℝ)*(T/k)

def sample (T : ℝ) (k : ℕ) (m : ℝ → ℝ) : MassSpace :=
  sorted (step fun i => m (levels T k i))

def inBin (T : ℝ) (k : ℕ) (j : Fin k) (a : ℝ) :=
  j.val * (T/k) < a ∧ a ≤ levels T k j

def missed (z a : Fin n → ℝ) (T : ℝ) :=
  ∑ i, if T < a i then z i ^ 2 else 0

def collisions (z a : Fin n → ℝ) (T : ℝ) (k : ℕ) :=
  ∑ j : Fin k, ∑ i, ∑ l, if i ≠ l ∧ inBin T k j (a i) ∧ inBin T k j (a l)
    then z i * z l else 0

def reading (x : Fin n → ℝ) (q : ℝ) (a : Fin n → ℝ) (s : ℝ) :=
  stopTime x q s a - s/q

def meanSquareTail (z : Fin n → ℝ) (T : ℝ) :=
  ∑ i, z i ^ 2 * Real.exp (-(T*z i))

def experiment (A : GraphArray) (n : ℕ) (F : MassSpace → (ℝ → ℝ) → ℝ) :=
  ∑ G, A.ν n G * ∫ a,
    F (masses (A.x n) G) (work (componentRow (A.x n) G) a)
      ∂Fluctuation.clocks (componentRow (A.x n) G)

end Forward
end Entrance
