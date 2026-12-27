module

public import BalancedExchange.Forced

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

-- BEGIN PERMUTATION DEFINITIONS
/-- The exceptional vertex and its label are both represented by `none`. -/
def complete (p : V → Option B) : Option V → Option B
  | none => none
  | some v => p v

/-- Vertices that move when the final labels are renamed by a permutation. -/
def moved (p q : V → Option B) (σ : Equiv.Perm (Option B)) : Finset (Option V) :=
  univ.filter fun x => complete p x ≠ σ (complete q x)

/-- Original blocks from which at least one vertex moves. -/
def touched (p q : V → Option B) (σ : Equiv.Perm (Option B)) : Finset (Option B) :=
  (moved p q σ).image (complete p)

/-- The matrix of the distinguished vertex and the ordinary vertices. -/
def joined (w : V → V → ℝ) (z : V → ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | none, some v => z v
  | some v, none => z v
  | some u, some v => w u v
-- END PERMUTATION DEFINITIONS

variable {σ : Equiv.Perm (Option B)}

omit [DecidableEq V] in
theorem moved_iff {x : Option V} :
    x ∈ moved p q σ ↔ complete p x ≠ σ (complete q x) := by simp [moved]

omit [DecidableEq V] in
theorem moved_some {x : V} :
    some x ∈ moved p q σ ↔ p x ≠ σ (q x) := moved_iff

omit [DecidableEq V] in
theorem moved_id (p q : V → Option B) :
    #(moved p q (Equiv.refl _)) = edits p q := by
  classical
  have eq : moved p q (Equiv.refl _) = (univ.filter fun x => p x ≠ q x).image some := by
    ext x
    cases x <;> simp [moved_iff, complete]
  rw [eq, card_image_of_injective _ (Option.some_injective _)]
  rfl

omit [DecidableEq V] in
theorem moved_cap (p q : V → Option B) (σ : Equiv.Perm (Option B)) :
    #(touched p q σ) ≤ #(moved p q σ) := card_image_le

omit [DecidableEq V] in
theorem complete_spec (p : V → Option B) (n : ℕ) :
    Balanced (complete p) n ↔ Reserved p n := by
  classical
  have blank_eq : block (complete p) none = insert none ((block p none).image some) := by
    ext x
    cases x <;> simp [in_block, complete]
  have eq (i : B) : block (complete p) (some i) = (block p (some i)).image some := by
    ext x
    cases x <;> simp [in_block, complete]
  rw [Balanced, Option.forall, blank_eq, card_insert_of_notMem (by simp)]
  simp only [eq, card_image_of_injective _ (Option.some_injective _)]
  rfl

omit [DecidableEq V] in
/-- The reserved-place model is the cut on the full vertex set.
    See `lem:joined`. -/
theorem joined_cut (w : V → V → ℝ) (z : V → ℝ) (p : V → Option B) :
    cut (joined w z) (complete p) = augmented w z p := by
  simp only [cut, Fintype.sum_option, joined, complete, ite_true, zero_add, sum_add_distrib, augmented]
  rw [two_mul, ← add_assoc, add_comm _ (∑ _, ∑ _, _)]
  congr 2
  exact sum_congr rfl fun x _ => by split_ifs <;> grind

end BalancedExchange
