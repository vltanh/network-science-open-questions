module

public import StrictExchange.Centres

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k : ℕ} {y : Plan V k}

theorem two_le_sum {X : Type} [Fintype X] (f : X → ℤ) (nn : ∀ u, 0 ≤ f u)
    {u v : X} (ne : u ≠ v) : f u + f v ≤ ∑ w, f w := by
  simpa [ne] using sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ {u,v}) (fun w _ _ => nn w)

def slice (y : Plan V k) (i j : Fin k) : ℤ :=
  ∑ a : Index V, bit (y (inr (i,a)) = j)

/-- All strict majorities of anchor sets in destination blocks have
    the name of their source. -/
def Aligned (y : Plan V k) : Prop :=
  ∀ i j, i ≠ j → slice y i j ≤ 8 * (size V : ℤ)

theorem slice_nn (y : Plan V k) (i j : Fin k) : 0 ≤ slice y i j :=
  sum_nonneg fun _ _ => bit_nn _

theorem slice_row (y : Plan V k) (i : Fin k) :
    ∑ j, slice y i j = 15 * (size V : ℤ) := by
  unfold slice
  rw [sum_comm]
  have eq (x : Fin k) : ∑ j, bit (x = j) = 1 := by
    simp only [bit_swap x _]
    exact bit_one x
  simp [eq, Index]

theorem slice_col (bal : Balanced y (16 * size V)) (j : Fin k) :
    ∑ i, slice y i j ≤ 16 * (size V : ℤ) := by
  have := bal j
  rw [load_parts, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [← this]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nn _)

theorem majority_inj (bal : Balanced y (16 * size V)) {i j a b : Fin k}
    (ia : 8 * (size V : ℤ) < slice y i a) (jb : 8 * (size V : ℤ) < slice y j b) :
    a = b ↔ i = j := by
  constructor
  · rintro rfl
    by_contra different
    have hi := (two_le_sum (fun l => slice y l a) (fun l => slice_nn y l a) different).trans
      (slice_col bal a)
    omega
  · rintro rfl
    by_contra different
    have hi := (two_le_sum (slice y i) (slice_nn y i) different).trans_eq (slice_row y i)
    omega

/-- Each large intersection fixes at most one name on either side.
    See `lem:align`. -/
theorem align (bal : Balanced y (16 * size V)) :
    ∃ σ : Equiv.Perm (Fin k), Aligned (σ ∘ y) := by
  let D := {u : Fin k × Fin k // 8 * (size V : ℤ) < slice y u.1 u.2}
  obtain ⟨σ, eq⟩ := extend_names (fun u : D => u.val.1) (fun u => u.val.2)
    (fun u v => majority_inj bal u.property v.property) univ
  refine ⟨σ, fun i j ne => ?_⟩
  have same : slice (σ ∘ y) i j = slice y i (σ.symm j) := by
    simp [slice, Equiv.eq_symm_apply]
  rw [same]
  by_contra! gt
  have h := eq ⟨(i,σ.symm j),gt⟩ (mem_univ _)
  exact ne (by simpa using h)

end StrictExchange
end
