module

public import BalancedExchange.Price

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}
  {c : Finset V → ℝ} {fee : V → ℝ} {l h : Finset V → B} {g : ℝ}

/-- Pair outgoing and incoming members. Marginal gains along the
    matching add at the original partition. See `lem:prices`. -/
theorem prices (lam : Hierarchy L) (hp : Reserved p n) (old : ∀ S ∈ L, Equitable p S)
    (lo : ∀ S, Low p S (l S)) (hi : ∀ S, High p S (h S))
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      (∀ S ∈ L, Equitable r S) → edits p r ≤ n + 1 →
      objective L c fee p - objective L c fee r ≤ g)
    (us : U ⊆ block p none) (ws : ∀ v ∈ W, p v ≠ none) (sizes : #U = #W) :
    price L c fee p l h U W ≤ (#U : ℝ) * g := by
  induction U using Finset.strongInductionOn generalizing W with
  | _ U ih =>
    by_cases u0 : U.Nonempty
    · have v0 := card_pos.mp (sizes ▸ card_pos.mpr u0 : 0 < #W)
      obtain ⟨u, hu, v, hv, step_ok⟩ := choose_pair lam u0 v0
      have up := in_block.mp (us hu)
      have vp := ws v hv
      obtain ⟨r, hr, tr, even, cost⟩ := realize lam hp old up vp
      have drop := price_drop c fee old lo hi up vp tr even hu hv step_ok
      have le := bound u v r up vp hr tr even cost
      have sizes' : #(U.erase u) = #(W.erase v) := by
        rw [card_erase_of_mem hu, card_erase_of_mem hv, sizes]
      have small := ih _ (erase_ssubset hu) ((erase_subset _ _).trans us)
        (fun x hx => ws x (erase_subset _ _ hx)) sizes'
      have ct : (#U : ℝ) = ↑(#(U.erase u)) + (1 : ℝ) := by
        exact_mod_cast (card_erase_add_one hu).symm
      rw [ct, add_mul, one_mul]
      linarith
    · have nil := not_nonempty_iff_eq_empty.mp u0
      have nil' := card_eq_zero.mp (sizes ▸ (nil ▸ card_empty) : #W = 0)
      simp [nil, nil', price, rate, delta]

/-- A trade bound scales by the number of outgoing members of the
    exceptional block, independently of all other changes.
    See `thm:trade-gap`. -/
theorem trade_gap (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S)
    (hp : Reserved p n) (hq : Reserved q n) (old : ∀ S ∈ L, Equitable p S)
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      (∀ S ∈ L, Equitable r S) → edits p r ≤ n + 1 →
      objective L c fee p - objective L c fee r ≤ g) :
    objective L c fee p - objective L c fee q ≤
      (↑(#(block p none \ block q none)) : ℝ) * g := by
  choose l lo using getLow p
  choose h hi using getHigh p
  apply le_trans (price_bound old pos lo hi q)
  apply prices lam hp old lo hi bound (W := block q none \ block p none) sdiff_subset
  · exact fun v hv hm => (mem_sdiff.mp hv).2 (in_block.mpr hm)
  · have a := hp.1
    have b := hq.1
    obtain ⟨x, y⟩ := parts_sdiff (block p none) (block q none)
    rw [x, y, card_sdiff_of_subset inter_subset_left, card_sdiff_of_subset inter_subset_right]
    omega

end BalancedExchange
