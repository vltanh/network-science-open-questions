module

public import SphereContributions.Cuts

/-! Spatial bounds from the cut criterion. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n : ℕ} {H : Graph n} {r : ℝ} {x : Positions n}

@[simp] theorem coord_root (x : Positions n) (c : Fin 3) : coord x 0 c = 0 := by
  simp [coord]

@[simp] theorem coord_vertex (x : Positions n) (i : Fin n) (c : Fin 3) :
    coord x i.succ c = x (i,c) := by
  simp [coord]

theorem edge_bound (hr : 0 < r) (hx : x ∈ region H r) {e : Edge n} (he : e ∈ H)
    (c : Fin 3) : |coord x e.1 c - coord x e.2 c| < r := by
  have h : delta x e c ^ 2 < r ^ 2 :=
    lt_of_le_of_lt (single_le_sum (fun i _ => sq_nonneg (delta x e i)) (mem_univ c)) (hx e he)
  change |delta x e c| < r
  nlinarith [sq_abs (delta x e c)]

/-- Connectivity bounds the support of every pinned coordinate. -/
theorem support_cut (hh : hits (cuts n) H) (hr : 0 < r) (hx : x ∈ region H r)
    (i : Vertex n) (c : Fin 3) : |coord x i c| ≤ n*r := by
  let R (j : ℕ) := univ.filter (fun v : Vertex n => |coord x v c| ≤ j*r)
  have mem (j : ℕ) (v : Vertex n) : v ∈ R j ↔ |coord x v c| ≤ j*r := by
    simp [R]
  have zero (j : ℕ) : (0 : Vertex n) ∈ R j := by
    rw [mem, coord_root, abs_zero]
    positivity
  by_contra! bad
  have missing (j : ℕ) (hj : j ≤ n) : i ∉ R j := by
    rw [mem]
    exact not_le.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hr.le) bad)
  have step (j : ℕ) (hj : j < n) : R j ⊂ R (j+1) := by
    apply (ssubset_iff_of_subset ?_).mpr
    · let T : Finset (Vertex n) := univ \ R j
      have hC : crossing (R j) T ∈ cuts n := by
        refine mem_filter.mpr ⟨mem_univ _, R j, T, ⟨0, zero j⟩,
          ⟨i, mem_sdiff.mpr ⟨mem_univ _, missing j hj.le⟩⟩, disjoint_sdiff, ?_, rfl⟩
        rw [show R j ∪ T = univ from union_sdiff_of_subset (subset_univ _)]
        simp [Vertex]
      obtain ⟨e, hce, he⟩ := not_disjoint_iff.mp (hh _ hC)
      have h := edge_bound hr hx he c
      have ext (v w : Vertex n) (hvw : |coord x v c - coord x w c| < r)
          (hv : v ∈ R j) (hw : w ∈ T) : ∃ a ∈ R (j+1), a ∉ R j := by
        refine ⟨w, (mem _ _).mpr ?_, (mem_sdiff.mp hw).2⟩
        rw [Nat.cast_add, Nat.cast_one]
        have b := (mem _ _).mp hv
        have t := abs_sub_le (coord x w c) (coord x v c) 0
        rw [sub_zero, sub_zero, abs_sub_comm (coord x w c)] at t
        linarith
      rcases (mem_filter.mp hce).2 with h1 | h1
      · exact ext _ _ h h1.1 h1.2
      · rw [abs_sub_comm] at h
        exact ext _ _ h h1.1 h1.2
    · intro v hv
      rw [mem] at hv ⊢
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have size (j : ℕ) (hj : j ≤ n) : j+1 ≤ #(R j) := by
    induction j with
    | zero => exact card_pos.mpr ⟨0, zero _⟩
    | succ j ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (card_lt_card (step j hj)))
  have hLt : #(R n) < #(univ : Finset (Vertex n)) :=
    card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr ⟨i, mem_univ _, missing n le_rfl⟩)
  simp [Vertex] at hLt
  exact (not_lt_of_ge (size n le_rfl)) (Nat.lt_succ_of_le hLt)

theorem support_cube (hh : hits (cuts n) H) (hr : 0 < r) :
    region H r ⊆ Set.Icc (fun _ => -(n*r)) (fun _ => n*r) := by
  intro x hx
  have b (c : Coordinate n) : |x c| ≤ n*r := by
    obtain ⟨i,k⟩ := c
    simpa using support_cut hh hr hx i.succ k
  exact ⟨fun c => (abs_le.mp (b c)).1, fun c => (abs_le.mp (b c)).2⟩

theorem region_finite (hh : hits (cuts n) H) (hr : 0 < r) :
    volume (region H r) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono (support_cube hh hr))
  exact isCompact_Icc.measure_ne_top

theorem point_in_grid {h : ℝ} (hh : hits (cuts n) H) (hpos : 0 < h) (q : Lattice n)
    (hq : point h q ∈ region H 1) : q ∈ grid n h := by
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  obtain ⟨i,k⟩ := i
  have b := support_cut hh zero_lt_one hq i.succ k
  simp only [coord_vertex, point, abs_mul, abs_of_pos hpos, mul_one] at b
  have bp : |(q (i,k) : ℝ)| ≤ (⌈(n : ℝ) / h⌉₊ : ℝ) :=
    le_trans ((le_div_iff₀ hpos).mpr (by rwa [mul_comm])) (Nat.le_ceil _)
  have bz : |q (i,k)| ≤ (⌈(n : ℝ) / h⌉₊ : ℤ) := by exact_mod_cast bp
  exact abs_le.mp bz

end

end SphereContributions
