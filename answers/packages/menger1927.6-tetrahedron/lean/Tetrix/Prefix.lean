module

public import Tetrix.Address

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


def initialWord (k : ℕ) (u : Address) : Fin k → Letter := fun j => u j

theorem continuous_initialWord (k : ℕ) : Continuous (initialWord k) :=
  continuous_pi fun j => continuous_apply j.val

theorem congr_offset {k : ℕ} {u v : Address} (h : ∀ j < k, u j = v j) (i : Letter) :
    offset k u i = offset k v i := by
  unfold offset
  exact Finset.sum_congr rfl fun j m => by rw [h j (Finset.mem_range.mp m)]

theorem congr_cell {k : ℕ} {u v : Address} (h : ∀ j < k, u j = v j) : cell k u = cell k v := by
  unfold cell
  simp only [congr_offset h]

theorem depends {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    (f : X → Y) (c : Continuous f) (P : X → Prop) (h : ∀ x y, f x = f y → (P x ↔ P y)) :
    IsClosed {x | P x} := by
  have eq : {x | P x} = f ⁻¹' (f '' {x | P x}) := by
    ext x
    exact ⟨fun a => ⟨x, a, rfl⟩, fun ⟨y, b, e⟩ => (h y x e).mp b⟩
  rw [eq]
  exact (isClosed_discrete _).preimage c

/-- A point of the tetrahedral curve has an address consistent at all depths. See `lem:coherent`. -/
theorem coherent (x : Point) :
    x ∈ tetrahedron ↔ ∃ u : Address, ∀ k, x ∈ cell k u := by
  constructor
  · intro t
    let B := fun k => {u : Address | x ∈ cell k u}
    have cl : ∀ k, IsClosed (B k) := by
      intro k
      apply depends (initialWord k) (continuous_initialWord k)
      intro u v h
      rw [congr_cell (u := u) (v := v) (k := k)
        (fun j m => congrFun h ⟨j, m⟩)]
    obtain ⟨u, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
      (fun k u h => shrink k u h) (fun k => mem_iUnion.mp (mem_iInter.mp t k))
      (cl 0).isCompact cl
    rw [mem_iInter] at m
    exact ⟨u, m⟩
  · rintro ⟨u, m⟩
    exact mem_iInter.mpr fun k => mem_iUnion.mpr ⟨u, m k⟩

/-- Nearby points have close offsets and conversely with a fixed loss in radius. See `lem:comparison`. -/
theorem compare (k : ℕ) {u v : Address} {x y : Point}
    (a : x ∈ cell k u) (b : y ∈ cell k v) :
    (dist x y ≤ radius k → Near k u v) ∧ (Near k u v → dist x y ≤ 3 * radius k) := by
  constructor
  · intro h i
    have d := dist_pi_le_iff (radius_pos k).le |>.mp h i
    rw [Real.dist_eq, abs_le] at d
    rw [abs_le]
    constructor <;> linarith [a.2 i, b.2 i, gap a i, gap b i]
  · intro t
    refine (dist_pi_le_iff (mul_nonneg (by norm_num) (radius_pos k).le)).mpr fun i => ?_
    rw [Real.dist_eq, abs_le]
    have d := abs_le.mp (t i)
    constructor <;> linarith [a.2 i, b.2 i, gap a i, gap b i]

/-- Each comparison reads just the prefixes through the tested scales. See `lem:prefix`. -/
theorem finitePrefix {X : Type} [MetricSpace X] (r : ℕ → ℕ) (k : ℕ) (x y : X)
    {u v s t : Address} (a : ∀ j < max k (r k), u j = s j)
    (b : ∀ j < max k (r k), v j = t j) : Fits r k x y u v ↔ Fits r k x y s t := by
  have one : ∀ j, j ≤ max k (r k) → (Near j u v ↔ Near j s t) := by
    intro j hj
    simp only [Near, congr_offset (k := j) (u := u) (v := s)
      (fun n m => a n (m.trans_le hj)), congr_offset (k := j) (u := v) (v := t)
      (fun n m => b n (m.trans_le hj))]
  simp only [Fits, one _ (le_max_left _ _), one _ (le_max_right _ _)]

end Tetrix
