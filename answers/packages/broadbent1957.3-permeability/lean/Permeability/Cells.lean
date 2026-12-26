module

public import Permeability.Defs

public section

namespace Permeability

theorem short_cell (n : ℕ) (hn : n < 5) :
    cellCount false n = cellCount true n := by
  have h : ∀ j : Fin 5, cellCount false j = cellCount true j := by decide +kernel
  exact h ⟨n, hn⟩

theorem gap_cell : cellCount false 5 = 16 ∧ cellCount true 5 = 12 := by
  decide +kernel

/-- A first repeat closes a cycle of length at least 2a+1.
The walk has to reach the final layer before returning. -/
theorem repeat_time {L a i j : ℕ} (cycle : i + 2*a + 1 ≤ j)
    (far : 2*L+1 ≤ i+j) :
    L+a+1 ≤ j ∧ (j = L+a+1 → i+a = L) := by omega

/-- The same length estimate when a first repeat must pass a given layer,
but need not contain a horizontal step. -/
theorem touch_time {L i j g : ℕ} (r : ℕ → ℕ) (o : r 0 = 0)
    (step : ∀ n, r (n+1) ≤ r n + 1) (back : ∀ n, r n ≤ r (n+1) + 1)
    (cycle : i + g ≤ j) (rep : r i = r j) (t : ℕ) (ht : t ≤ j) (hit : L ≤ r t) :
    2*L+g ≤ 2*j := by
  have up : ∀ n, r n ≤ n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := step n; omega
  have down : ∀ n ≥ t, r t + t ≤ r n + n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => have := back n; omega
  have := down j ht
  have := up i
  have := up t
  omega

/-- A horizontal edge gives one more unit of travel time. -/
theorem terminal_time {L i j a : ℕ} (r : ℕ → ℕ) (o : r 0 = 0)
    (step : ∀ n, r (n+1) ≤ r n + 1) (back : ∀ n, r n ≤ r (n+1) + 1)
    (cycle : i + 2*a+1 ≤ j) (rep : r i = r j) (t : ℕ) (ht : t < j)
    (hit : L ≤ r t) (hor : L ≤ r (t+1)) :
    L+a+1 ≤ j ∧ (j = L+a+1 → i+a = L) := by
  have up : ∀ n, r n ≤ n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := step n; omega
  have down : ∀ n ≥ t+1, r (t+1) + (t+1) ≤ r n + n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => have := back n; omega
  have := down j ht
  have := up i
  have := up t
  exact repeat_time cycle (by omega)

end Permeability
