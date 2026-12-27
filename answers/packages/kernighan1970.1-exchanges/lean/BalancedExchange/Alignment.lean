module

public import BalancedExchange.Rotation
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

-- BEGIN BLOCK DEFINITIONS
/-- Number of old blocks with at least one departing vertex. -/
def changed (p q : V → B) : ℕ := #((univ.filter fun x => p x ≠ q x).image p)

/-- Pairwise optimality quantifies over all balanced repartitions
    changing at most two old blocks. -/
def Pairwise (w : V → V → ℝ) (p : V → B) (n : ℕ) : Prop :=
  ∀ q : V → B, Balanced q n → changed p q ≤ 2 → cut w p ≤ cut w q
-- END BLOCK DEFINITIONS

omit [DecidableEq V] in
theorem rename_cut {D : Type} [DecidableEq D] (w : V → V → ℝ) (x : V → D)
    (σ : Equiv.Perm D) : cut w (σ ∘ x) = cut w x := by
  simp [cut]

omit [DecidableEq V] in
theorem align {r : Option V → Option B} (hr : Balanced r n) :
    ∃ q : V → Option B, ∃ σ : Equiv.Perm (Option B), Reserved q n ∧ r = σ ∘ complete q := by
  let σ := Equiv.swap none (r none)
  let q (v : V) := σ.symm (r (some v))
  have eq : r = σ ∘ complete q := by
    funext x
    cases x with
    | none => simp [complete, σ]
    | some v => simp [complete, q]
  refine ⟨q, σ, (complete_spec q n).mp ?_, eq⟩
  intro i
  have h : block (complete q) i = block r (σ i) := by
    ext x
    rw [in_block, in_block, eq]
    simp
  rw [h, hr]

theorem swap_changed {D : Type} [DecidableEq D] (x : V → D) (u v : V) :
    changed x (exchange x u v) ≤ 2 := by
  have cap : #({x u, x v} : Finset D) ≤ 2 := by
    by_cases e : x u = x v
    · simp [e]
    · rw [card_pair e]
  refine le_trans (card_le_card ?_) cap
  intro d hd
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  simp only [exchange] at ht
  grind

omit [DecidableEq V] in
theorem changed_le {x y : V → B} [Fintype B] :
    changed x y ≤ min (Fintype.card B) (edits x y) :=
  le_min (card_le_univ _) card_image_le

omit [DecidableEq V] in
theorem complete_edits (p q : V → Option B) : edits (complete p) (complete q) = edits p q :=
  moved_id p q

omit [DecidableEq V] in
theorem rename_moved (p q : V → Option B) (σ : Equiv.Perm (Option B)) :
    edits (complete p) (σ ∘ complete q) = #(moved p q σ) ∧
    changed (complete p) (σ ∘ complete q) = #(touched p q σ) := ⟨rfl,rfl⟩

omit [DecidableEq B] [Fintype V] in
theorem complete_swap (p : V → Option B) (u v : V) :
    complete (exchange p u v) = exchange (complete p) (some u) (some v) := by
  funext t
  cases t <;> simp [complete, exchange]

end BalancedExchange
