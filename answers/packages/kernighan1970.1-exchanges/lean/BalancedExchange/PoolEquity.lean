module

public import BalancedExchange.PoolCost

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {a : V → ℝ} {w : V → V → ℝ} {c : Finset V → ℝ} {L : Finset (Finset V)}
  {U : Finset B} {n : ℕ} {r s : E → B} {z : V → E → ℝ} {k : E → E → ℝ}

omit [Fintype V] [Fintype B] in
theorem pool_exchange (U : Finset B) (p : V → B) (u v : V) :
    pool U (exchange p u v) = exchange (pool U p) u v := by
  funext x
  by_cases xu : x = u
  · subst x
    simp [pool, exchange]
  by_cases xv : x = v
  · subst x
    simp [pool, exchange, xu]
  simp [pool, exchange, xu, xv]

variable [DecidableEq E]

omit [DecidableEq B] [Fintype V] [Fintype E] [Fintype B] in
theorem jump (p : V → B) (r : E → B) (u v : V) :
    exchange (Sum.elim p r) (.inl u) (.inl v) = Sum.elim (exchange p u v) r := by
  funext x
  cases x <;> simp [exchange]

/-- Stability on the blocks with no exceptions enforces equity on
    the full colors outside any enlarged pool. See `lem:pool-equity`. -/
theorem pool_equity (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 < c S) (rep : Represents w a L c)
    (hp : Balanced (Sum.elim p r) n) (sr : ∀ e, r e ∈ U)
    (stable : ∀ u v, (∀ e, p u ≠ r e) → (∀ e, p v ≠ r e) →
      cut (combined w z k) (Sum.elim p r) ≤
        cut (combined w z k) (exchange (Sum.elim p r) (.inl u) (.inl v))) :
    ∀ S ∈ L, Equitable (pool U p) S := by
  have bound (u v : V) (hu : pool U p u ≠ none) (hv : pool U p v ≠ none) :
      energy L c (pool U p) ≤ energy L c (exchange (pool U p) u v) := by
    rw [Ne, pool_blank] at hu hv
    have le := stable u v (fun e eq => hu (eq ▸ sr e)) (fun e eq => hv (eq ▸ sr e))
    have hq := balanced_exchange hp (.inl u) (.inl v)
    rw [jump] at le hq
    have fixed (i : B) (hi : i ∈ U) : block p i = block (exchange p u v) i :=
      (other_block rfl rfl (show i ≠ p u by grind) (show i ≠ p v by grind)).symm
    rw [← sub_nonpos, ← pool_exchange, ← pool_cost rep hp hq sr fixed z k]
    exact sub_nonpos.mpr le
  intro S hs i j
  by_cases ne : i = j
  · subst j
    omega
  exact equity_pair lam pos (pool_full hp sr) bound ne hs

omit [DecidableEq E] in
theorem good_pool [Nonempty {i : B // i ∉ U}] (pos : ∀ S ∈ L, 0 < c S)
    {t : V → Option {i : B // i ∉ U}} (blanks : block t none = block (pool U q) none)
    (even : ∀ S ∈ L, Equitable t S) : energy L c t ≤ energy L c (pool U q) := by
  refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ (pos S hs).le
  have same : blank t S = blank (pool U q) S := by simp [blank, countAt, blanks]
  have ct := count_total t S
  have cq := count_total (pool U q) S
  have le := equi_min (even S hs) (y := tally (pool U q) S) (by omega)
  rw [square_parts, square_parts, same]
  exact_mod_cast add_le_add_right le _

end BalancedExchange
