module

public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FringeLaw

def level (n : ℕ) : ℝ := 1 + ∑ i ∈ range n, (1 / ((i : ℝ) + 1))

def rate : ℕ → ℝ
  | 0 => 1 / 7
  | n + 1 => ((n : ℝ) + 1) * level n / (level n + 2 + 1 / ((n : ℝ) + 1))

def discount (k : ℕ) : ℝ := ∏ j ∈ range k, rate j / (1 + rate j)

def credit : ℕ → ℝ
  | 0 => 1 / 4
  | n + 1 => ((n : ℝ) + 1) * level n

abbrev State (n : ℕ) := Fin n → ℕ

def jump {n : ℕ} (x : State n) (i : Fin n) : State (n + 1) :=
  Fin.cons 0 (Function.update x i (x i + 1))

def total {n : ℕ} (x : State n) : ℝ := ∑ i, rate (x i)

def stock {n : ℕ} (x : State n) : ℝ := ∑ i, credit (x i)

def transfer {n : ℕ} (x : State n) (g : State (n + 1) → ℝ) : ℝ :=
  (∑ i, rate (x i) * g (jump x i)) / (1 + total x)

def survival : ℕ → {n : ℕ} → State n → ℝ
  | 0, _, _ => 1
  | k + 1, _, x => transfer x (fun y => survival k y)

def tail (k : ℕ) : ℝ := survival k (n := 1) (fun _ => 0)

def mass (k : ℕ) : ℝ := tail k - tail (k + 1)

end FringeLaw
-- END SHARED DEFINITIONS

open FringeLaw
open scoped Classical

namespace FringeLawChallenge

theorem rateBounds (k : ℕ) :
    1 / 7 ≤ rate k ∧ (k ≠ 0 → rate k < k) := by sorry

theorem increasing : StrictMono rate := by sorry

theorem slope :
    Tendsto (fun k : ℕ => rate (k+1) / ((k : ℝ) + 1)) atTop (𝓝 1) := by sorry

theorem creditRule (k : ℕ) :
    rate k * (1 + credit (k + 1) - credit k) = credit k := by sorry

theorem childSum (m : ℕ) :
    ∑ j ∈ range m, discount (j + 1) = 1 / 4 - 1 / (4 * level m) := by sorry

theorem defective : HasSum (fun j : ℕ => discount (j + 1)) (1 / 4) := by sorry

theorem oneJump {n : ℕ} (x : State n) :
    transfer x (fun y => 1 + 4 / 3 * stock y) = 4 / 3 * stock x := by sorry

theorem horizon (m : ℕ) {n : ℕ} (x : State n) :
    ∑ k ∈ range m, survival k x ≤ 1 + 4 / 3 * stock x := by sorry

theorem hazard (k : ℕ) {n : ℕ} (x : State n) :
    0 ≤ survival k x - survival (k+1) x ∧
    ((n : ℝ) + k) * (survival k x - survival (k+1) x) ≤ 7 * survival k x := by sorry

theorem integrable :
    Summable tail ∧ ∑' k, tail k ≤ 4 / 3 := by sorry

theorem distribution :
    (∀ k, 0 ≤ mass k) ∧ HasSum mass 1 := by sorry

theorem monotoneDecay (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k)
    (hd : Antitone b) (hs : Summable b) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * b k) atTop (𝓝 0) := by sorry

theorem noSquare :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2 * mass k) atTop (𝓝 0) := by sorry

end FringeLawChallenge
