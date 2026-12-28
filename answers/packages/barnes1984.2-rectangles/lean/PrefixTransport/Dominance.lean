module

public import PrefixTransport.Cumulative

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

def Ceiling (P : Problem) (F : Table) : Prop :=
  ∀ i < P.m, ∀ j < P.n, F (i + 1) (j + 1) ≤
    min (F i (j + 1) + P.a i) (min (F (i + 1) j + P.b j) (F (P.g i) (j + 1) + P.cap i j))

theorem ceiling_iff (P : Problem) (x : Table) : Upper P x ↔ Ceiling P (total x) := by
  constructor
  · rintro ⟨hr, hs, hg⟩ i hi j hj
    refine le_min ?_ (le_min ?_ ?_)
    · rw [total_row]
      exact add_le_add_right (hr i hi j hj) _
    · rw [total_col]
      exact add_le_add_right (hs i hi j hj) _
    · have h := hg i hi j hj
      rw [total_slab x _ _ _ ((P.first i).trans (Nat.le_succ i))] at h
      linarith
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj
      have he := (le_min_iff.mp (h i hi j hj)).1
      rw [total_row] at he
      exact (add_le_add_iff_left _).mp he
    · intro i hi j hj
      have he := (le_min_iff.mp (le_min_iff.mp (h i hi j hj)).2).1
      rw [total_col] at he
      exact (add_le_add_iff_left _).mp he
    · intro i hi j hj
      have he := (le_min_iff.mp (le_min_iff.mp (h i hi j hj)).2).2
      rw [total_slab x _ _ _ ((P.first i).trans (Nat.le_succ i))]
      linarith

private theorem dom (P : Problem) (x y : Table) (hx : Recurrence P (total x))
    (hy : Ceiling P (total y)) (i j : ℕ) (hi : i ≤ P.m) (hj : j ≤ P.n) :
    total y i j ≤ total x i j := by
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      rw [hx.2.2 i hi j hj]
      apply (hy i hi j hj).trans
      apply min_le_min
      · exact add_le_add_left (dom P x y hx hy i (j + 1) (by omega) hj) _
      apply min_le_min
      · exact add_le_add_left (dom P x y hx hy (i + 1) j hi (by omega)) _
      · exact add_le_add_left
          (dom P x y hx hy (P.g i) (j + 1) ((P.first i).trans (by omega)) hj) _
termination_by i + j
decreasing_by
  · omega
  · omega
  · have := P.first i
    omega

/-- The output dominates all signed tables respecting the prefix bounds. See `lem:greatest`. -/
theorem greatest (P : Problem) (x : Table) (hx : Greedy P x) :
    Upper P x ∧ ∀ y, Upper P y → Dominates P x y := by
  have h := ((cumulative P).2 x).mp hx
  exact ⟨(ceiling_iff P x).mpr fun i hi j hj => (h.2.2 i hi j hj).le,
    fun y hy i hi j hj => dom P x y h ((ceiling_iff P y).mp hy) i j hi hj⟩

end PrefixTransport
