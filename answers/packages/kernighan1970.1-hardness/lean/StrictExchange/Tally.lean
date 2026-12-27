module

public import StrictExchange.Credit

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

def selected (y : Plan V k) : Finset V := univ.filter fun v => y (inl (R.root,v)) = R.second

def tally (y : Plan V k) (i : Fin k) : ℤ := ∑ v, bit (R.going y (i,v))

def bonus (y : Plan V k) : ℤ := bit (R.going y R.special)

def volume (S : Finset V) : ℤ := ∑ v, bit (v ∈ S) * (R.degree v : ℤ)

@[simp] theorem selected_iff {v : V} : v ∈ R.selected y ↔ y (inl (R.root,v)) = R.second := by
  simp [selected]

theorem goes_root (y : Plan V k) (v : V) :
    R.going y (R.root,v) ↔ v ∈ R.selected y := by
  simp [going, eligible, second]

@[simp] theorem count_mem (S : Finset V) : ∑ v, bit (v ∈ S) = (#S : ℤ) := by
  rw [sum_bits]
  simp

theorem tally_root (y : Plan V k) : R.tally y R.root = (#(R.selected y) : ℤ) := by
  simp only [tally, R.goes_root, count_mem]

theorem tally_le (y : Plan V k) {i : Fin k} (ne : i ≠ R.root) :
    R.tally y i ≤ (h : ℤ) := by
  calc
    _ ≤ ∑ v, bit (v ∈ R.fill) := sum_le_sum fun v _ => bit_imp fun e => e.1.resolve_left ne
    _ = _ := by rw [count_mem, R.full]

theorem margin (y : Plan V k) (u : Player V k) :
    bit (R.going y u) * ((R.border u : ℤ) - (size V + 2 : ℤ)) =
      bit (u.1 = R.root) *
        (bit (u.2 ∈ R.selected y) * ((R.degree u.2 : ℤ) + 1 - h)) +
      bit (u = R.special) * R.bonus y := by
  rcases u with ⟨i,v⟩
  by_cases e : i = R.root
  · subst i
    have ne : (R.root,v) ≠ R.special := fun ht => R.second_ne (congrArg Prod.fst ht).symm
    have bor : R.border (R.root,v) = size V + 3 + R.degree v - h := by simp [border]
    rw [R.goes_root, bor, bit_no ne, zero_mul, add_zero,
      bit_yes (show (R.root,v).1 = R.root from rfl), one_mul]
    have := R.room
    congr 1
    dsimp only
    omega
  by_cases spe : (i,v) = R.special
  · have bor : R.border R.special = size V + 2 + 1 := by
      simp [border, special, R.second_ne, R.marked]
    rw [spe, bor]
    simp [bonus, show R.special.1 ≠ R.root from R.second_ne, bit]
  by_cases f : v ∈ R.fill
  · simp [border, e, f, spe, bit]
  · simp [border, going, eligible, e, f, spe, bit]

/-- A forward mover at the root gains its degree minus (h - 1). The marked mover gives one bonus. See `lem:tally`. -/
theorem tally_credit (y : Plan V k) :
    ∑ u, R.credit y u = R.volume (R.selected y) - (#(R.selected y) : ℤ) * (h - 1 : ℤ) +
      R.bonus y - R.errors y * (size V + 2 : ℤ) := by
  simp only [R.credit_by_move y, R.margin y, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    errors, bit_one, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, bit_univ]
  unfold volume
  have sel := count_mem (R.selected y)
  simp only [mul_sub, mul_add, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul, sel]
  ring

end Design

end StrictExchange
end
