module

public import BalancedExchange.TradeGap

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}
  {c : Finset V → ℝ} {fee : V → ℝ} {l h : Finset V → B} {g : ℝ}

omit [Fintype B] [Nonempty B] in
theorem Reserved.swap (hp : Reserved p n) (pu : p u ≠ none) (pv : p v ≠ none) :
    Reserved (exchange p u v) n := by
  have eq := other_block (p := p) (u := u) (v := v) rfl rfl (Ne.symm pu) (Ne.symm pv)
  refine ⟨by rw [eq]; exact hp.1, fun i => ?_⟩
  by_cases same : p u = p v
  · rw [show exchange p u v = p by funext x; unfold exchange; split_ifs <;> grind]
    exact hp.2 _
  have aux {x y : V} (hx : p x = some i) (h : p x ≠ p y) :
      #(block (exchange p x y) (some i)) = n := by
    rw [← hx, source_block rfl rfl h, card_insert_of_notMem (by simp [in_block, Ne.symm h]),
      card_erase_add_one (in_block.mpr rfl), hx]
    exact hp.2 _
  by_cases xu : some i = p u
  · exact aux xu.symm same
  by_cases xv : some i = p v
  · rw [exchange_comm]
    exact aux xv.symm (Ne.symm same)
  rw [other_block rfl rfl xu xv]
  exact hp.2 _

theorem charge_positive {d : ℤ} (large : 1 < d) : 0 < charge d d := by
  have a : (1 : ℝ) < (d : ℝ) := by exact_mod_cast large
  rw [charge, abs_of_pos (by omega : 0 < d)]
  exact mul_pos (by linarith) (by linarith)

omit [Nonempty B] in
theorem equity_pair (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 < c S) (hp : Reserved p n)
    (bound : ∀ u v, p u ≠ none → p v ≠ none →
      energy L c p ≤ energy L c (exchange p u v)) (ne : i ≠ j) (hs : S ∈ L) :
    tally p S i ≤ tally p S j + 1 := by
  let I := block p (some i)
  let J := block p (some j)
  have bd (u v : V) (ui : p u = some i) (vj : p v = some j) :
      energy L c p - energy L c (exchange p u v) ≤ 0 :=
    sub_nonpos.mpr (bound u v (by simp [ui]) (by simp [vj]))
  have le := residual_bound (U := I) (W := J) lam bd (by simp [ne]) Subset.rfl Subset.rfl
    (by unfold I J; rw [hp.2 i, hp.2 j]) (fun _ _ => by unfold I J Between; omega)
  by_contra! bad
  have large : 1 < delta I J S := by
    unfold delta I J
    unfold tally countAt at bad
    omega
  have nz := mul_pos (pos S hs) (charge_positive large)
  have part : c S * charge (delta I J S) (delta I J S) ≤ budget L c I J I J :=
    single_le_sum (f := fun T => c T * charge (delta I J T) (delta I J T))
      (fun T ht => mul_nonneg (pos T ht).le (factorial_nonneg _)) hs
  change 2 * budget L c I J I J ≤ _ at le
  linarith

omit [Nonempty B] in
/-- Swap stability between ordinary blocks forces equity on every
    positive cluster. See `lem:equity`. -/
theorem equity (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 < c S) (hp : Reserved p n)
    (bound : ∀ u v, p u ≠ none → p v ≠ none →
      objective L c fee p ≤ objective L c fee (exchange p u v)) :
    ∀ S ∈ L, Equitable p S := by
  have bd (u v : V) (hu : p u ≠ none) (hv : p v ≠ none) :
      energy L c p ≤ energy L c (exchange p u v) := by
    have h := bound u v hu hv
    rw [objective, objective, other_block rfl rfl (Ne.symm hu) (Ne.symm hv)] at h
    linarith
  intro S hs i j
  by_cases ne : i = j
  · subst i
    omega
  exact equity_pair lam pos hp bd ne hs

end BalancedExchange
