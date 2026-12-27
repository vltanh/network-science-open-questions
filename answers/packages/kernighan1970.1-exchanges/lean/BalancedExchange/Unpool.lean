module

public import BalancedExchange.PoolEquity

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {a : V → ℝ} {w : V → V → ℝ} {c : Finset V → ℝ} {L : Finset (Finset V)}
  {U : Finset B} {n : ℕ} {r s : E → B} {z : V → E → ℝ} {k : E → E → ℝ}
  {t : V → Option {i : B // i ∉ U}}

/-- Assign pooled members their requested labels, retaining the
    equitable colors of every vertex outside the pool. -/
def unpool (U : Finset B) (t : V → Option {i : B // i ∉ U}) (q : V → B) (v : V) : B :=
  match t v with
  | none => q v
  | some i => i.val

omit [DecidableEq V] [Fintype B] in
theorem out_iff (bl : block t none = block (pool U q) none) (v : V) :
    t v = none ↔ q v ∈ U := by rw [← in_block, bl, in_block, pool_blank]

omit [DecidableEq V] [Fintype B] in
theorem unpool_fixed (bl : block t none = block (pool U q) none) {i : B} (hi : i ∈ U) :
    block (unpool U t q) i = block q i := by
  ext v
  rw [in_block, in_block, unpool]
  cases e : t v with
  | none => rfl
  | some j =>
    have ne : q v ∉ U := fun h => by have := (out_iff bl v).mpr h; grind
    have := j.property
    simp only
    grind

omit [DecidableEq V] [Fintype B] in
theorem pool_unpool (bl : block t none = block (pool U q) none) :
    pool U (unpool U t q) = t := by
  funext v
  cases e : t v with
  | none =>
    rw [pool_blank, unpool, e]
    exact (out_iff bl v).mp e
  | some j => rw [pool_color, unpool, e]

omit [DecidableEq V] [Fintype B] in
theorem unpool_balanced (hq : Balanced (Sum.elim q s) n) (ss : ∀ e, s e ∈ U)
    (bl : block t none = block (pool U q) none) (ht : Uniform t n) :
    Balanced (Sum.elim (unpool U t q) s) n := by
  refine (fixed_size hq).mpr fun i => ?_
  by_cases hi : i ∈ U
  · rw [unpool_fixed bl hi]
  let j : {i : B // i ∉ U} := ⟨i,hi⟩
  have row := ht j
  rw [← pool_unpool bl, pool_block] at row
  have old := pool_full hq ss j
  rw [pool_block] at old
  exact old.trans row.symm

omit [Fintype B] in
theorem unpool_edits (p : V → B) (bl : block t none = block (pool U q) none) :
    edits p (unpool U t q) ≤ edits (pool U p) t +
      #(block (pool U p) none ∩ block (pool U q) none) := by
  let Y := univ.filter fun v => pool U p v ≠ t v
  let X := block (pool U p) none ∩ block (pool U q) none
  refine (card_le_card (t := Y ∪ X) ?_).trans (card_union_le _ _)
  intro v hv
  have change := (mem_filter.mp hv).2
  by_cases h : pool U p v = t v
  · refine mem_union.mpr (.inr (mem_inter.mpr ?_))
    cases e : t v with
    | none => exact ⟨in_block.mpr (h.trans e), by rw [← bl]; exact in_block.mpr e⟩
    | some j =>
      have eq := (pool_color U p v j).mp (h.trans e)
      exact (change (by rw [unpool, e]; exact eq)).elim
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, h⟩))

omit [DecidableEq V] [Fintype B] in
theorem edit_sum (p q : V → B) (r s : E → B) :
    edits (Sum.elim p r) (Sum.elim q s) = edits p q + edits r s := by
  have sets : (univ.filter fun x => Sum.elim p r x ≠ Sum.elim q s x) =
      (univ.filter fun x => p x ≠ q x).disjSum (univ.filter fun x => r x ≠ s x) := by
    ext x
    cases x <;> simp
  rw [edits, sets, card_disjSum]
  rfl

end BalancedExchange
