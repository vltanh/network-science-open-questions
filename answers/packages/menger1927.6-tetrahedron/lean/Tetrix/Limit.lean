module

public import Tetrix.Grid

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


open Filter

theorem closed_target : IsClosed tetrahedron := by
  refine isClosed_iInter fun k => ?_
  rw [stage, ← sUnion_range]
  exact (finite_cells k).isClosed_sUnion (by rintro _ ⟨u, rfl⟩; exact cell_closed _ _)

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

theorem tail {g : ℕ → Point} {δ : ℕ → ℝ}
    (p : ∀ j, 0 < δ j) (h : ∀ j m, j ≤ m → dist (g (m+1)) (g m) ≤ radius (m+3) * δ j)
    (j m : ℕ) (le : j ≤ m) : dist (g m) (g j) ≤ radius j * δ j / 4 := by
  have bound : dist (g m) (g j) ≤ (radius j - radius m) * δ j / 4 := by
    induction m, le using Nat.le_induction with
    | base => simp
    | succ m le ih =>
      have eq : radius (m+3) = radius m / 8 := by
        rw [half (m+2), half (m+1), half m]
        ring
      have b := h j m le
      rw [eq] at b
      rw [half m]
      linarith [dist_triangle (g (m+1)) (g m) (g j)]
  linarith [mul_pos (radius_pos m) (p j)]

/-- A controlled sequence of approximations converges uniformly to an embedding. See `lem:limit`. -/
theorem assemble {X : Type} [MetricSpace X] [CompactSpace X] (r : ℕ → X → X)
    (g : ℕ → X → Point) (δ : ℕ → ℝ) (near : ∀ x, Filter.Tendsto (fun m => r m x) Filter.atTop (𝓝 x))
    (cont : ∀ m, Continuous (g m)) (img : ∀ m x, g m x ∈ tetrahedron)
    (pos : ∀ m, 0 < δ m ∧ δ m ≤ 1)
    (sep : ∀ m x y, radius m ≤ dist (r m x) (r m y) → δ m ≤ dist (g m x) (g m y))
    (inc : ∀ j m, j ≤ m → ∀ x, dist (g (m+1) x) (g m x) ≤ radius (m+3) * δ j) :
    ∃ f : X → Point, Topology.IsEmbedding f ∧ (∀ x, f x ∈ tetrahedron) ∧
      TendstoUniformly g f Filter.atTop := by
  have bd : ∀ x j m, j ≤ m → dist (g m x) (g j x) ≤ radius j * δ j / 4 :=
    fun x => tail (g := fun i => g i x) (δ := δ) (fun i => (pos i).1)
      (fun i j t => inc i j t x)
  have le : ∀ j, radius j * δ j / 4 ≤ radius j := fun j => by
    linarith [mul_le_mul_of_nonneg_left (pos j).2 (radius_pos j).le, radius_pos j]
  have c : ∀ x, CauchySeq (fun m => g m x) := by
    intro x
    refine Metric.cauchySeq_iff'.mpr fun ε ep => ?_
    obtain ⟨j, sm⟩ := small ep
    exact ⟨j, fun m t => (bd x j m t).trans_lt ((le j).trans_lt sm)⟩
  choose f conv using fun x => cauchySeq_tendsto_of_complete (c x)
  have dev : ∀ m x, dist (f x) (g m x) ≤ radius m * δ m / 4 :=
    fun m x => le_of_tendsto ((conv x).dist tendsto_const_nhds)
      ((eventually_ge_atTop m).mono (bd x m))
  have unif : TendstoUniformly g f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε ep => ?_
    exact (radius_tendsto.eventually_lt_const ep).mono fun m t x =>
      (dev m x).trans_lt ((le m).trans_lt t)
  have inj : Injective f := by
    intro x y eq
    by_contra ne
    obtain ⟨m, sm⟩ := (radius_tendsto.eventually_lt
      ((near x).dist (near y)) (dist_pos.mpr ne)).exists
    have b := sep m x y sm.le
    have gap := dist_triangle (g m x) (f x) (g m y)
    rw [dist_comm (g m x) (f x)] at gap
    have v := dev m y
    rw [← eq] at v
    have t : radius m ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    linarith [dev m x, (pos m).1, mul_le_mul_of_nonneg_right t (pos m).1.le]
  have fc := unif.continuous (Eventually.of_forall cont).frequently
  exact ⟨f, (fc.isClosedEmbedding inj).isEmbedding,
    fun x => closed_target.mem_of_tendsto (conv x) (Eventually.of_forall fun m => img m x), unif⟩

end Tetrix
