module

public import SphereContributions.Geometry

/-! From lattice multiplicity to the pinned hard-sphere volume. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n : ℕ} {H : Graph n} {h : ℝ}

theorem tile_volume (hp : 0 < h) (q : Lattice n) :
    volume.real (tile h q) = h^(3*n) := by
  have b : point h q ≤ fun i => point h q i + h := by intro i; linarith
  rw [Measure.real, tile, Real.volume_pi_Ico_toReal b]
  simp [Coordinate, Nat.mul_comm]

theorem tile_disjoint (hp : 0 < h) (s : Finset (Lattice n)) :
    (↑s : Set (Lattice n)).PairwiseDisjoint (tile h) := by
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hab (((tile_iff hp a x).mp hx).symm.trans ((tile_iff hp b x).mp hy))

theorem tile_finite (q : Lattice n) : volume (tile h q) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono (s := tile h q)
    (t := Set.Icc (point h q) (fun i => point h q i + h)) ?_)
  · exact isCompact_Icc.measure_ne_top
  · intro x hx
    exact ⟨fun i => (hx i (Set.mem_univ _)).1, fun i => (hx i (Set.mem_univ _)).2.le⟩

theorem tiled (hp : 0 < h) (s : Finset (Lattice n)) :
    volume.real (⋃ q ∈ s, tile h q) = h^(3*n) * #s := by
  rw [measureReal_biUnion_finset (tile_disjoint hp s)
    (fun _ _ => MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))
    (fun _ _ => tile_finite _)]
  simp [tile_volume hp, mul_comm]

/-- A two-sided relative bound at each connected diagram. -/
theorem diagram_mesh (hh : hits (cuts n) H) (hp : 0 < h) (hs : 2*h < 1) :
    let C := h^(3*n) * (#((grid n h).filter fun q => point h q ∈ region H 1) : ℝ)
    (1-2*h)^(3*n) * integral H ≤ C ∧ C ≤ (1+2*h)^(3*n) * integral H := by
  let s := (grid n h).filter fun q => point h q ∈ region H 1
  let U := ⋃ q ∈ s, tile h q
  have hm : region H (1-2*h) ⊆ U := by
    intro x hx
    have ht : x ∈ tile h (index h x) := (tile_iff hp _ _).mpr rfl
    have hq := tile_lower hp hs ht hx
    exact Set.mem_biUnion (mem_filter.mpr ⟨point_in_grid hh hp _ hq, hq⟩) ht
  have hM : U ⊆ region H (1+2*h) := by
    intro x hx
    obtain ⟨q,hq,ht⟩ := Set.mem_iUnion₂.mp hx
    exact tile_upper hp ht (mem_filter.mp hq).2
  have hf : volume (region H (1+2*h)) ≠ ⊤ := region_finite hh (by positivity)
  have hf' : volume U ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono hM)
  have b := And.intro (measureReal_mono hm hf') (measureReal_mono hM hf)
  rw [scale_integral H (sub_pos.mpr hs),
    scale_integral H (show 0 < 1+2*h by positivity), show volume.real U = _ from tiled hp s] at b
  exact b

theorem mesh_swap (n m : ℕ) (h : ℝ) :
    meshSum n m h = factor n * ∑ H ∈ stars n m,
      h^(3*n) * (#((grid n h).filter fun q => point h q ∈ region H 1) : ℝ) := by
  unfold meshSum
  simp_rw [count_available]
  rw [sum_comm, mul_sum]
  simp_rw [sum_boole]

theorem factor_nonneg (n : ℕ) : 0 ≤ factor n := by
  unfold factor V
  positivity

theorem contribution_nonneg (n m : ℕ) : 0 ≤ contribution n m :=
  mul_nonneg (factor_nonneg n) (sum_nonneg fun _ _ => measureReal_nonneg)

/-- Every edge count has the same relative grid error factors. -/
theorem uniform_mesh (n m : ℕ) (hp : 0 < h) (hs : 2*h < 1) :
    (1-2*h)^(3*n) * contribution n m ≤ meshSum n m h ∧
    meshSum n m h ≤ (1+2*h)^(3*n) * contribution n m := by
  rw [mesh_swap, contribution, mul_left_comm _ (factor n), mul_left_comm _ (factor n)
    (∑ H ∈ stars n m, integral H)]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (factor_nonneg n)
    rw [mul_sum]
    exact sum_le_sum fun H hH => (diagram_mesh (mem_filter.mp hH).2 hp hs).1
  · refine mul_le_mul_of_nonneg_left ?_ (factor_nonneg n)
    rw [mul_sum]
    exact sum_le_sum fun H hH => (diagram_mesh (mem_filter.mp hH).2 hp hs).2

end

end SphereContributions
