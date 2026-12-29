module

public import RankTilt.Quadratic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] [DecidableEq V] {M : V → V → ℝ} {W : V → V → V → ℝ}

def middleCut (W : V → V → V → ℝ) (p : ℝ) (J S : Finset V) : ℝ :=
  ∑ g, ∑ i, ∑ j, (if g ∈ J ∧ i ∉ J ∧ j ∉ J then (1:ℝ) else 0) *
    (if g ∈ S then 0 else W g i j * bit p S i * bit p S j)

def outerCoeffs (W : V → V → V → ℝ) (J X : Finset V) (i j : V) : ℝ :=
  ∑ g ∈ J \ X, W g i j

theorem middle_average (hw : outerMatrix M W) (p b : ℝ) (S : Finset V) :
    bern (1/2) univ (fun J => (8*b)*middleCut W p J S) = b*outerForm W p S := by
  simp only [middleCut,bern_scale,bern_sum,bern_mul,outerForm,mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : W g i j = 0
  · simp [h]
  obtain ⟨h₁,h₂,h₃⟩ := hw.1 _ _ _ h
  rw [bern_triple (mem_univ _) (mem_univ _) (mem_univ _) h₁ h₂ h₃]
  ring

theorem outer_coeff_bound (hw : outerMatrix M W) (J X : Finset V) (i j : V) :
    |outerCoeffs W J X i j| ≤ M i j :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => abs_nonneg _).trans (hw.2 i j))

theorem middle_sum (W : V → V → V → ℝ) (p : ℝ) (J S : Finset V) :
    middleCut W p J S = ∑ i ∈ univ \ J, ∑ j ∈ univ \ J,
      outerCoeffs W J S i j * bit p S i * bit p S j := by
  have he : univ \ J = univ.filter (· ∉ J) := by ext; simp
  have hg : J \ S = univ.filter (fun g => g ∈ J ∧ g ∉ S) := by ext; simp
  simp only [middleCut,outerCoeffs,he,hg,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  by_cases hi : i ∈ J
  · simp [hi]
  simp only [hi,not_false_eq_true,ite_true]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J
  · simp [hj]
  simp only [hj,not_false_eq_true,ite_true,and_true]
  refine sum_congr rfl fun g _ => ?_
  by_cases hx : g ∈ J <;> by_cases hy : g ∈ S <;> simp [hx,hy]

theorem middle_value (hw : outerMatrix M W) (p : ℝ) {J X Y : Finset V}
    (hx : X ⊆ J) (hy : Y ⊆ univ \ J) :
    middleCut W p J (X ∪ Y) = quadForm (outerCoeffs W J X) p (univ \ J) Y := by
  have he : J \ (X ∪ Y) = J \ X := by
    ext i
    simp only [mem_sdiff,mem_union]
    grind
  rw [middle_sum,quadForm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [bit_union_right p hi hx,bit_union_right p hj hx,outerCoeffs,he]
  split
  · subst j
    have h₀ : ∀ g, W g i i = 0 := fun g => by
      by_contra h₁
      exact (hw.1 g i i h₁).2.2 rfl
    simp [h₀]
  rfl

/-- A distinct middle site can be conditioned on before applying the quadratic bound. -/
theorem outerBound {V : Type} [Fintype V] [DecidableEq V]
    {M : V → V → ℝ} {W : V → V → V → ℝ} {A D K p b : ℝ} (h : boundedMatrix M A D)
    (hw : outerMatrix M W) (hr : quadRegime A D K p (8*b)) :
    bern p univ (fun S => if tame M p K univ S then Real.exp (b * outerForm W p S) else 0) ≤
      Real.exp (256*(8*b)^2*p^2*A*D*Fintype.card V) := by
  have hp := hr.2.1
  apply color_transfer hp univ _ _ (fun J S => (8*b)*middleCut W p J S)
    (middle_average hw p b)
  intro J hJ
  rw [bern_split p hJ]
  refine bern_le hp fun X hX => ?_
  apply le_trans _ (quadraticBound h (outer_coeff_bound hw J X) hr (univ \ J))
  refine bern_mono hp fun Y hY => ?_
  by_cases ht : tame M p K univ (X ∪ Y)
  · rw [ite_eq_left ht,ite_eq_left (tame_right (fun i j => (h.2.2.1 i j).1) hX ht),
      middle_value hw p hX hY]
  rw [ite_eq_right ht]
  split <;> positivity

end RankTilt
