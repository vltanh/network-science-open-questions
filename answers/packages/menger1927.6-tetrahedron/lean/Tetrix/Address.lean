module

public import Tetrix.Cells

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


variable {x : Point} {k : ℕ} {u : Address}

theorem shrink (k : ℕ) (u : Address) : cell (k+1) u ⊆ cell k u := by
  rintro x ⟨s, t⟩
  refine ⟨s, fun i => le_trans ?_ (t i)⟩
  rw [append]
  exact le_add_of_nonneg_right (by split; exact (radius_pos _).le; exact le_rfl)

theorem gap (a : x ∈ cell k u) (i : Letter) : x i ≤ offset k u i + radius k := by
  have le := Finset.single_le_sum (f := fun j => x j - offset k u j)
    (fun j _ => sub_nonneg.mpr (a.2 j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, a.1, mass] at le
  linarith

/-- The sup distance between two points of a depth k cell is at most the scale radius. See `lem:diameter`. -/
theorem locate (k : ℕ) (u : Address) {x y : Point}
    (a : x ∈ cell k u) (b : y ∈ cell k u) : dist x y ≤ radius k := by
  refine (dist_pi_le_iff (radius_pos _).le).mpr fun i => ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [gap a i, gap b i, a.2 i, b.2 i]

theorem cell_closed (k : ℕ) (u : Address) : IsClosed (cell k u) := by
  have eq : cell k u = {x : Point | (∑ i, x i) = 1} ∩
      ⋂ i, {x : Point | offset k u i ≤ x i} := by ext; simp [cell]
  rw [eq]
  refine (isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
  exact continuous_finsetSum _ fun i _ => continuous_apply i

theorem vertex (k : ℕ) (u : Address) (i : Letter) :
    (fun j => offset k u j + if i = j then radius k else 0) ∈ cell k u := by
  refine ⟨?_, fun _ => le_add_of_nonneg_right (by split; exact (radius_pos _).le; exact le_rfl)⟩
  simp [Finset.sum_add_distrib, mass]

theorem compact_zero (u : Address) : IsCompact (cell 0 u) := by
  refine isCompact_Icc.of_isClosed_subset (cell_closed _ _)
    (s := Icc (0 : Point) (fun _ => 1)) ?_
  intro x t
  exact ⟨fun i => by simpa [offset] using t.2 i,
    fun i => by simpa [offset, radius] using gap t i⟩

theorem small {ε : ℝ} (e : 0 < ε) : ∃ k, radius k < ε :=
  exists_pow_lt_of_lt_one e (by norm_num : (1 / 2 : ℝ) < 1)

/-- Each infinite address specifies exactly one point. See `lem:coding`. -/
theorem coding (u : Address) : ∃! x : Point, ∀ k, x ∈ cell k u := by
  obtain ⟨x, m⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => cell k u)
      (fun k => shrink k u) (fun k => ⟨_, vertex k u 0⟩) (compact_zero u) (fun k => cell_closed k u)
  rw [mem_iInter] at m
  refine ⟨x, m, fun y my => ?_⟩
  by_contra ne
  obtain ⟨k, lt⟩ := small (dist_pos.mpr ne)
  exact lt.not_ge (locate k u (my k) (m k))

end Tetrix
