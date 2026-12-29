module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Band

def hit (u x : ℕ) : ℝ := if u = x then 1 else 0

def window (m u z : ℕ) := ∑ i ∈ range m, hit u (z+i)

def variation (m u v z : ℕ) :=
  ∑ i ∈ range m, |window m u (z+i) - window m v (z+i)|

variable {V Ω : Type} [Fintype V] [Fintype Ω]

def cost (w : List V → V → ℝ) : {k : ℕ} → List V → (Fin k → V) → ℝ
  | 0, _, _ => 1
  | _k+1, p, x => w p (x 0) * cost w (x 0 :: p) (Fin.tail x)

def load (bin : V → ℕ) (u : ℕ) := ∑ i, hit u (bin i)

def delta (bin : V → ℕ) (u v : ℕ) (i : V) := hit u (bin i) - hit v (bin i)

def link (bin : V → ℕ) (e : ℕ × ℕ) := load bin e.1 - load bin e.2

def energy (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (j : ℕ) (o : Ω) :=
  ∑ e ∈ S j, (2^j * link (B o) e)^6

/-- A chain of histogram differences from an empty bin to each occupied bin. -/
def Routes (bin : V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) :=
  ∀ x : V, ∃ p : ℕ → ℕ × ℕ, (∀ j < J, p j ∈ S j) ∧
    load bin (bin x) = ∑ j ∈ range J, link bin (p j)

def key (bin : V → ℕ) (x : V) := Fintype.card V * bin x + (Fintype.equivFin V x).val

def rank (bin : V → ℕ) (x : V) :=
  (univ.filter fun y => key bin y < key bin x).card

def Layout (bin : V → ℕ) (A : ℝ) :=
  Function.Injective (rank bin) ∧ (∀ x, rank bin x < Fintype.card V) ∧
    ∀ x y : V, bin x ≤ bin y →
      (rank bin y : ℝ) ≤ rank bin x + (↑(bin y - bin x) + 1 : ℝ) * A

end Band
-- END SHARED DEFINITIONS
