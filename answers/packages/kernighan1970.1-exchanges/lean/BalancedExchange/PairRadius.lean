module

public import BalancedExchange.Alignment

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

variable {w : V → V → ℝ} {z : V → ℝ} {x y : Option V → Option B}

omit [DecidableEq V] [Fintype B] [Nonempty B] in
theorem rename_size {x : V → B} (hx : Balanced x n) (σ : Equiv.Perm B) : Balanced (σ ∘ x) n := by
  intro b
  have eq : block (σ ∘ x) b = block x (σ.symm b) := by
    ext v
    rw [in_block, in_block, Function.comp_apply, Equiv.eq_symm_apply]
  rw [eq, hx]

omit [DecidableEq V] [Fintype B] [Nonempty B] in
theorem rename_distance (x y : V → B) (σ : Equiv.Perm B) :
    edits (σ ∘ x) (σ ∘ y) = edits x y := by simp [edits]

omit [DecidableEq V] [Fintype B] [Nonempty B] in
theorem forced_change {w : V → V → ℝ} {x y : V → B} (pair : Pairwise w x n)
    (hy : Balanced y n) (better : cut w y < cut w x) : 3 ≤ changed x y :=
  Nat.le_of_not_lt fun h => (not_lt_of_ge (pair y hy (by omega))) better

omit [Fintype B] [Nonempty B] in
theorem normal_bound (hp : Balanced x n) (pair : Pairwise (joined w z) x n)
    (σ : Equiv.Perm (Option B)) (eq : x = σ ∘ complete p) (u v : V) :
    augmented w z p ≤ augmented w z (exchange p u v) := by
  have le := pair _ (balanced_exchange hp (some u) (some v)) (swap_changed x _ _)
  have commute : exchange x (some u) (some v) = σ ∘ complete (exchange p u v) := by
    rw [eq, complete_swap]
    funext t
    simp only [exchange, Function.comp_apply]
    split_ifs <;> rfl
  rwa [commute, eq, rename_cut, rename_cut, joined_cut, joined_cut] at le

/-- A pairwise optimum that admits an improvement has a short
    improving interchange. See `cor:pair-radius`. -/
theorem pair_radius (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hx : Balanced x n) (pair : Pairwise (joined w z) x n)
    (hy : Balanced y n) (better : cut (joined w z) y < cut (joined w z) x) :
    ∃ r : Option V → Option B, Balanced r n ∧ cut (joined w z) r < cut (joined w z) x ∧
      edits x r ≤ n+1 ∧ 3 ≤ changed x r ∧ changed x r ≤ min (Fintype.card B + 1) (n+1) := by
  obtain ⟨p, σ, hp, eq⟩ := align hx
  obtain ⟨q, τ, hq, rfl⟩ := align hy
  have stable := normal_bound hx pair σ eq
  rw [eq, rename_cut, rename_cut, joined_cut, joined_cut] at better
  obtain ⟨u, v, r, _, _, hr, _, cap, good⟩ := radius sym four hp hq (fun a b _ _ => stable a b) better
  have full := rename_size ((complete_spec r n).mpr hr) σ
  have gain : cut (joined w z) (σ ∘ complete r) < cut (joined w z) x := by
    rwa [eq, rename_cut, rename_cut, joined_cut, joined_cut]
  have dist : edits x (σ ∘ complete r) ≤ n+1 := by
    rwa [eq, rename_distance, complete_edits]
  refine ⟨_, full, gain, dist, forced_change pair full gain, ?_⟩
  exact changed_le.trans (min_le_min (by simp) dist)

end BalancedExchange
