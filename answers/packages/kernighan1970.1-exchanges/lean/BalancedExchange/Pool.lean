module

public import BalancedExchange.BlankSet

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {a : V → ℝ} {w : V → V → ℝ} {c : Finset V → ℝ} {L : Finset (Finset V)}
  {U : Finset B} {n : ℕ} {r s : E → B} {z : V → E → ℝ} {k : E → E → ℝ}

/-- Pool the labels used by exceptions into a single blank label. -/
def pool (U : Finset B) (p : V → B) (v : V) : Option {i : B // i ∉ U} :=
  if h : p v ∈ U then none else some ⟨p v, h⟩

omit [DecidableEq V] [Fintype V] [Fintype B] in
theorem pool_blank (U : Finset B) (p : V → B) (v : V) :
    pool U p v = none ↔ p v ∈ U := by
  unfold pool
  split <;> simp_all

omit [DecidableEq V] [Fintype V] [Fintype B] in
theorem pool_color (U : Finset B) (p : V → B) (v : V) (i : {i : B // i ∉ U}) :
    pool U p v = some i ↔ p v = i.val := by
  unfold pool
  split
  · have := i.property
    simp
    grind
  · simp [Subtype.ext_iff]

omit [DecidableEq V] [Fintype B] in
theorem pool_block (U : Finset B) (p : V → B) (i : {i : B // i ∉ U}) :
    block (pool U p) (some i) = block p i.val := by ext; simp [in_block, pool_color]

omit [DecidableEq V] [Fintype B] in
theorem vacant (sr : ∀ e, r e ∈ U) {i : B} (hi : i ∉ U) : block r i = ∅ := by
  ext e
  simp only [in_block, notMem_empty, iff_false]
  intro eq
  exact hi (eq ▸ sr e)

omit [DecidableEq V] [Fintype B] in
theorem pool_full (hp : Balanced (Sum.elim p r) n) (sr : ∀ e, r e ∈ U) : Uniform (pool U p) n := by
  intro i
  have h := hp i.val
  rw [joined_size, vacant sr i.property, card_empty, Nat.add_zero] at h
  rwa [pool_block]

omit [DecidableEq V] in
theorem count_blank (hp : Balanced (Sum.elim p r) n) (sr : ∀ e, r e ∈ U) :
    #(block (pool U p) none) + Fintype.card E = #U * n := by
  have full := pool_full hp sr
  have all := total_blocks (pool U p)
  rw [Fintype.sum_option] at all
  have tot := total_blocks (Sum.elim p r)
  simp only [hp _, sum_const, card_univ, smul_eq_mul, Fintype.card_sum] at tot
  simp only [full _, sum_const, card_univ, smul_eq_mul, Fintype.card_subtype_compl,
    Fintype.card_coe] at all
  have cap := Nat.mul_le_mul_right n (card_le_univ U)
  rw [Nat.sub_mul] at all
  omega

omit [DecidableEq V] [Fintype B] in
theorem same_blanks (fixed : ∀ i ∈ U, block p i = block q i) :
    block (pool U p) none = block (pool U q) none := by
  have eq (v : V) (i : B) (hi : i ∈ U) : p v = i ↔ q v = i := by
    rw [← in_block, ← in_block, fixed i hi]
  ext v
  simp only [in_block, pool_blank]
  constructor
  · intro h
    rwa [show q v = p v from (eq v _ h).mp rfl]
  · intro h
    rwa [show p v = q v from (eq v _ h).mpr rfl]

end BalancedExchange
