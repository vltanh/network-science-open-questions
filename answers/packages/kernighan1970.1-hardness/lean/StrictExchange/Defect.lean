module

public import StrictExchange.Capacity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

/-- Ordered absent pairs within a selected set. -/
def holes (S : Finset V) : ℤ :=
  ∑ v, ∑ w, bit (v ∈ S ∧ w ∈ S ∧ v ≠ w ∧ ¬R.H.Adj v w)

def inside (S : Finset V) : ℤ :=
  ∑ v, ∑ w, bit (R.H.Adj v w) * (bit (v ∈ S) * bit (w ∈ S))

theorem holes_nn (S : Finset V) : 0 ≤ R.holes S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nn _

theorem perfect (wit : Witness R.H h S) : R.holes S = 0 := by
  unfold holes
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => bit_no ?_
  exact fun ⟨a,b,c,d⟩ => d (wit.2 _ a _ b c)

theorem hole_gap (sz : #S = h) (fail : ¬ Witness R.H h S) : 2 ≤ R.holes S := by
  have hn : ¬∀ v ∈ S, ∀ w ∈ S, v ≠ w → R.H.Adj v w := fun p => fail ⟨sz, p⟩
  push Not at hn
  obtain ⟨v, a, w, b, ne, no⟩ := hn
  let f (i j : V) := bit (i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ ¬R.H.Adj i j)
  have miss {i j : V} (eq : f i j = 1) : 1 ≤ ∑ t, f i t :=
    eq.symm.trans_le (single_le_sum (f := f i) (fun _ _ => bit_nn _) (mem_univ j))
  have row := two_le_sum (fun i => ∑ t, f i t) (fun _ => sum_nonneg fun _ _ => bit_nn _) ne
  have e₁ := miss (i := v) (j := w) (bit_yes ⟨a,b,ne,no⟩)
  have e₂ := miss (i := w) (j := v) (bit_yes ⟨b,a,Ne.symm ne,fun edge => no edge.symm⟩)
  refine le_trans ?_ row
  omega

theorem total_pairs (S : Finset V) :
    ∑ v, ∑ w, bit (v ∈ S) * (bit (w ∈ S) * bit (v ≠ w)) =
      (#S : ℤ) * ((#S : ℤ) - 1) := by
  have row (v : V) :
      ∑ w, bit (v ∈ S) * (bit (w ∈ S) * bit (v ≠ w)) =
        bit (v ∈ S) * ((#S : ℤ) - 1) := by
    by_cases hv : v ∈ S
    · simp only [bit_yes hv, one_mul, bit_ne, mul_sub, mul_one, sum_sub_distrib, count_mem]
      have diag : ∑ w, bit (w ∈ S) * bit (v = w) = 1 := by
        rw [sum_eq_single v]
        · simp [hv]
        · intro w _ ne
          simp [Ne.symm ne]
        · simp
      rw [diag]
    · simp [hv]
  simp only [row, ← sum_mul, count_mem]

/-- Each missing unordered pair accounts for both oriented gaps.
    See `lem:holes`. -/
theorem pair_count (S : Finset V) :
    R.inside S + R.holes S = (#S : ℤ) * ((#S : ℤ) - 1) := by
  rw [← total_pairs, inside, holes, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases ne : v = w
  · subst w
    simp [bit]
  by_cases e : R.H.Adj v w <;> simp [ne, e, bit_and]

end Design

end StrictExchange
end
