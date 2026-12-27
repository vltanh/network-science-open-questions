module

public import BalancedExchange.ForcedRows

@[expose] public section
open Finset
namespace BalancedExchange

variable {k n d q h m p : ℕ}

theorem width_cost (hk : 4 ≤ k) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (pairs : q = min (d/2) (k/4)) (rows : m = k-2*q)
    (height : h = (n-1)/2) (width : p = min (m/2) (q*h)) :
    min k (d*n) ≤ 12*p := by
  rcases le_total (m/2) (q*h) with le | le
  · rw [min_eq_left le] at width
    omega
  rw [min_eq_right le] at width
  rcases le_total (d/2) (k/4) with e|e
  · rw [min_eq_left e] at pairs
    have big := Nat.mul_le_mul (show d ≤ 3*q by omega) (show n ≤ 4*h by omega)
    apply (min_le_right k _).trans
    rw [width]
    exact big.trans_eq (by ring)
  · rw [min_eq_right e] at pairs
    have lim := Nat.le_mul_of_pos_right q (show 0 < h by omega)
    omega

theorem edit_budget (wide : min k (d*n) ≤ 12*p) (tall : n ≤ 4*h) :
    min (k*n) (d*n^2) ≤ 48*(h*p) := by
  refine le_trans (b := min k (d*n) * n) ?_ ((Nat.mul_le_mul wide tall).trans_eq (by ring))
  rcases le_total k (d*n) with le | le
  · rw [min_eq_left le]
    exact min_le_left _ _
  · rw [min_eq_right le, Nat.mul_assoc, ← pow_two]
    exact min_le_right _ _

theorem order_large (hk : 4 ≤ k) (hn : 3 ≤ n) (hd : 2 ≤ d) :
    FarExample k n d := by
  let q := min (d/2) (k/4)
  let h := (n-1)/2
  let m := k-2*q
  let p := min (m/2) (q*h)
  have hq : 0 < q := by omega
  have hh : 0 < h := by omega
  have hm : 0 < m := by omega
  have hp : 0 < p := lt_min (by omega) (Nat.mul_pos hq hh)
  have cap : 2*p ≤ m := by omega
  have room : q*(h+1)+p ≤ q*n := by
    have := Nat.mul_le_mul_left q (show h+1+h ≤ n by omega)
    rw [Nat.mul_add] at this
    omega
  have wide := width_cost (q := q) (m := m) (h := h) (p := p) hk hn hd rfl rfl rfl rfl
  have cost := edit_budget wide (show n ≤ 4*h by omega)
  obtain ⟨w, sym, four, strong, bal, pair, imp, lower⟩ :=
    forced_rows hq hm hn hp cap hh (by omega) room
  have size : Fintype.card (RowLabels q m) = k := by rw [row_count]; omega
  have budget : Fintype.card (Couple q) ≤ d := by simp [Couple]; omega
  refine far_of_symmetric (x := separate q m n) size budget sym four strong
    ⟨bal, pair, imp, fun x hx lt => ?_⟩
  obtain ⟨gain, ed, ch⟩ := lower x hx lt
  rw [size]
  have b := Nat.le_mul_of_pos_right k (show 0 < n by omega)
  refine ⟨gain, cost.trans (Nat.mul_le_mul_left _ ed), ?_⟩
  omega

/-- For deletion budget d at least two, both the edit bound and
    the bound on touched labels have the right order uniformly
    in the block size and the label count. See `thm:order`. -/
theorem sharp_order (hk : 3 ≤ k) (hn : 2 ≤ n) (hd : 2 ≤ d) : FarExample k n d := by
  by_cases small : k = 3 ∨ n = 2 ∧ d = 2
  · exact small_range hk hn hd small
  by_cases pair : n = 2
  · subst n
    exact pair_cycle hk (by omega)
  exact order_large (by omega) (by omega) hd

end BalancedExchange
