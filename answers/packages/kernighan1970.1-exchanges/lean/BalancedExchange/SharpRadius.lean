module

public import BalancedExchange.PairRadius

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

theorem stair_lower [Nonempty B] (alt : Alternates f) (a : Fin (n-1))
    (r : Option (Lane n B) → Option B) (hr : Balanced r n)
    (better : cut (joined (stairGraph f a) (incident f a)) r <
      cut (joined (stairGraph f a) (incident f a)) (complete initial)) :
    let w := joined (stairGraph f a) (incident f a)
    cut w (complete initial) - cut w r = 1 ∧
      n+1 ≤ edits (complete initial) r ∧
      #(univ.image f)+1 ≤ changed (complete initial) r := by
  obtain ⟨q, σ, hq, rfl⟩ := align hr
  rw [rename_cut, joined_cut, joined_cut] at better
  obtain ⟨gain, lim⟩ := worst_trade alt a hq better
  dsimp only
  rw [rename_cut, joined_cut, joined_cut, (rename_moved initial q σ).1,
    (rename_moved initial q σ).2]
  exact ⟨gain, lim σ⟩

/-- Nonnegative costs attain the escape radius and block bound
    simultaneously, even when all labels can change. See `thm:sharp-radius`. -/
theorem sharp_radius {m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (w : Lane n (Fin m) → Lane n (Fin m) → ℝ) (z : Lane n (Fin m) → ℝ)
      (x y : Option (Lane n (Fin m)) → Option (Fin m)),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, 0 ≤ w u v) ∧
      (∀ u, 0 ≤ z u) ∧ StrongTriangle w ∧ FourPoint w ∧ Balanced x n ∧ Pairwise (joined w z) x n ∧
      Balanced y n ∧ cut (joined w z) y < cut (joined w z) x ∧
      edits x y = n+1 ∧ changed x y = min (m+1) (n+1) ∧
      ∀ r : Option (Lane n (Fin m)) → Option (Fin m), Balanced r n →
        cut (joined w z) r < cut (joined w z) x →
        cut (joined w z) x - cut (joined w z) r = 1 ∧
        n+1 ≤ edits x r ∧ min (m+1) (n+1) ≤ changed x r := by
  let a : Fin (n-1) := ⟨0, by omega⟩
  let f := rotateLabel n hm
  let w := stairGraph f a
  let z := incident f a
  let x := complete (initial (n := n) (B := Fin m))
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have sym := stair_symmetric f a
  have four := four_of_rep sym (stair_rep f a) (stairs_lam f a) (fun _ _ => zero_le_one)
  have hx : Balanced x n := (complete_spec _ n).mpr (initial_reserved hn)
  have limit (r : Option (Lane n (Fin m)) → Option (Fin m)) (hr : Balanced r n)
      (better : cut (joined w z) r < cut (joined w z) x) :
      cut (joined w z) x - cut (joined w z) r = 1 ∧ n+1 ≤ edits x r ∧
        min (m+1) (n+1) ≤ changed x r := by
    have h := stair_lower (rotate_alt n hm) a r hr better
    rw [rotation_size, show min n m + 1 = min (m+1) (n+1) by omega] at h
    exact h
  have pair : Pairwise (joined w z) x n := by
    intro r hr few
    by_contra! better
    have le := (limit r hr better).2.2
    omega
  obtain ⟨q, hq, fill, _⟩ := existence f a
  have hq' := (complete_spec q n).mpr hq
  have gain : cut (joined w z) (complete q) < cut (joined w z) x := by
    unfold x w z
    rw [joined_cut, joined_cut]
    linarith [stair_difference f a hq, filled_gain fill]
  obtain ⟨y, hy, better, size, _, blocks⟩ := pair_radius sym four hx pair hq' gain
  rw [Fintype.card_fin] at blocks
  obtain ⟨_, distance, active⟩ := limit y hy better
  refine ⟨w, z, x, y, sym, fun u => by simp [w, stairGraph], stair_pos f a, ?_,
    flat_triangle sym (stair_rep f a) (stairs_lam f a) (fun _ _ => zero_le_one), four,
    hx, pair, hy, better, le_antisymm size distance, le_antisymm blocks active, limit⟩
  intro u
  unfold z incident
  linarith [(fare_limit f a u).2]

end BalancedExchange
