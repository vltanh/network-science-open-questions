module

public import DisjointDensity.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type} [Fintype V] [Fintype C]

def means (f : V × C → ℝ) (i : V) := avg (slice f i)

theorem form_inflate (C : Type) [Fintype C] [Nonempty C] (H : Kernel V)
    (f g : V × C → ℝ) :
    form (inflate C H) f g = Fintype.card C * form H (means f) (means g) := by
  rw [form_pieces]
  conv_rhs => unfold form
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [form, piece, inflate, means, avg, ← mul_sum, ← sum_mul]
  have hp : (Fintype.card C : ℝ) ≠ 0 := by positivity
  field_simp

theorem avg_box [Nonempty C] {f : C → ℝ} (h : Box f) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  have hp : 0 < (Fintype.card C : ℝ) := by positivity
  refine ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  simpa using (sum_le_sum (s:=univ) fun i _ => (h i).2)

theorem avg_compl [Nonempty C] (f : C → ℝ) :
    avg (fun c => 1 - f c) = 1 - avg f := by
  have hp : (Fintype.card C : ℝ) ≠ 0 := by positivity
  simp [avg, sum_sub_distrib, sub_div, hp]

/-- Fractional cuts of a uniformly duplicated loopless kernel can be rounded on the base.
See `lem:blockCut`. -/
theorem blockCut (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Kernel V) (hH : ∀ i, H i i = 0) (γ : ℝ) (h : CutBound H γ) :
    CutBound (inflate C H) γ := by
  intro S
  have hx : Box (means (mark S)) := by
    intro i
    apply avg_box
    intro c
    by_cases hp : (i,c) ∈ S <;> simp [slice, mark, hp]
  have hcomp : means (fun p => 1 - mark S p) = fun i => 1 - means (mark S) i := by
    ext i
    exact avg_compl (slice (mark S) i)
  obtain ⟨X, hX⟩ := roundCut V H hH _ hx
  rw [← form_mark, ← mark_compl, form_inflate, hcomp, Fintype.card_prod, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α:=ℝ) (Fintype.card C)),
    mul_le_mul_of_nonneg_left (h X) (Nat.cast_nonneg (α:=ℝ) (Fintype.card C))]

theorem avg_sq [Nonempty C] (f : C → ℝ) :
    (Fintype.card C : ℝ) * avg f ^ 2 ≤ ∑ i, f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  have hp : 0 < (Fintype.card C : ℝ) := by positivity
  unfold avg
  field_simp
  linarith

theorem length_means [Nonempty C] (f : V × C → ℝ) :
    Real.sqrt (Fintype.card C) * length₂ (means f) ≤ length₂ f := by
  apply le_of_sq_le_sq _ (length₂_nonneg f)
  rw [mul_pow, Real.sq_sqrt (by positivity), length₂_sq, length₂_sq, Fintype.sum_prod_type,
    mul_sum]
  exact sum_le_sum fun i _ => avg_sq (slice f i)

/-- Uniform duplication preserves the operator error after degree normalization.
See `lem:inflation`. -/
theorem inflation (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H R : Kernel V) (δ : ℝ) (hδ : 0 ≤ δ) (h : Near H R δ) :
    Near (inflate C H) (inflate C R) δ := by
  intro f g
  rw [form_inflate, form_inflate, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (h (means f) (means g)) (Nat.cast_nonneg _)).trans
  have h0 : (Fintype.card C : ℝ) * (δ * length₂ (means f) * length₂ (means g)) =
      δ * (Real.sqrt (Fintype.card C) * length₂ (means f)) *
        (Real.sqrt (Fintype.card C) * length₂ (means g)) := by
    conv_lhs => arg 1; rw [← Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [h0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (length_means f) hδ) (length_means g)
    (mul_nonneg (Real.sqrt_nonneg _) (length₂_nonneg _))
    (mul_nonneg hδ (length₂_nonneg _))

end DisjointDensity
