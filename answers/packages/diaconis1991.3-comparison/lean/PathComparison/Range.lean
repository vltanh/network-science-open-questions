module

public import PathComparison.Loads

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathComparison

/-- Evaluate the largest ratio over all normalized profiles in `thm:upper`. -/
theorem upperBound {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) :
    IsGreatest {s : ℝ | ∃ z, profile z ∧ ratio A z = s} (peak (fun i => ∑ f, A i f)) := by
  constructor
  · obtain ⟨f⟩ := ‹Nonempty F›
    refine ⟨fun _ => 1, ⟨fun _ => ⟨zero_lt_one, le_rfl⟩, f, rfl⟩, ?_⟩
    apply congrArg peak
    funext i
    simp [row]
  · rintro _ ⟨z, hz, rfl⟩
    refine peak_le _ _ fun i => le_trans ?_ (le_peak (fun j => ∑ f, A j f) i)
    exact sum_le_sum fun f _ => mul_le_of_le_one_right (ha i f) (hz.1 f).2

private lemma capFocus {I F : Type} [Fintype I] [Nonempty I] [Fintype F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) (b : ℝ) (f : F)
    (hf : column A f ≤ b) (ht : ∀ i, A i f = b → ∀ g, g ≠ f → A i g = 0) :
    ∃ z, profile z ∧ ratio A z ≤ b := by
  let s := fun i => ∑ g ∈ univ.erase f, A i g
  have feasible : ∀ i, ∃ t : ℝ, 0 < t ∧ A i f + s i * t ≤ b := by
    intro i
    rcases lt_or_eq_of_le ((le_peak (fun j => A j f) i).trans hf) with h|h
    · have hs : 0 ≤ s i := sum_nonneg fun g _ => ha i g
      have hsp : 0 < s i + 1 := by linarith
      refine ⟨(b - A i f) / (s i + 1), div_pos (sub_pos.mpr h) hsp, ?_⟩
      have bound := le_of_eq (mul_div_cancel₀ (b - A i f) hsp.ne')
      nlinarith [div_pos (sub_pos.mpr h) hsp]
    · have hz : s i = 0 := sum_eq_zero fun g hg => ht i h g (mem_erase.mp hg).1
      exact ⟨1, zero_lt_one, by simp [hz, h]⟩
  obtain ⟨u, hu⟩ := Classical.skolem.mp feasible
  obtain ⟨j, _, hj⟩ := exists_min_image univ u univ_nonempty
  let t := min 1 (u j)
  have ht0 : 0 < t := lt_min zero_lt_one (hu j).1
  have ht1 : t ≤ 1 := min_le_left _ _
  refine ⟨focus f t, ⟨?_, f, by simp [focus]⟩, ?_⟩
  · intro g
    by_cases he : g = f
    · simp [focus, he]
    · simpa [focus, he] using And.intro ht0 ht1
  · apply peak_le
    intro i
    have hs : 0 ≤ s i := sum_nonneg fun g _ => ha i g
    calc
      row A (focus f t) i = A i f + s i * t := by
        unfold row
        rw [← add_sum_erase _ _ (mem_univ f)]
        simp only [focus, ite_true, mul_one, s, sum_mul]
        congr 1
        exact sum_congr rfl fun g hg => by simp [(mem_erase.mp hg).1]
      _ ≤ A i f + s i * u i := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          ((min_le_right 1 (u j)).trans (hj i (mem_univ _))) hs) _
      _ ≤ b := (hu i).2

/-- Find the infimum and characterize its attainment in `thm:lower`. -/
theorem lowerBound {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) (m : ℝ) (hm : IsLeast (Set.range (column A)) m) :
    IsGLB {s : ℝ | ∃ z, profile z ∧ ratio A z = s} m ∧
      ((∃ z, profile z ∧ ratio A z = m) ↔
        ∃ f, column A f = m ∧ ∀ i, A i f = m → ∀ g, g ≠ f → A i g = 0) := by
  have bound : ∀ z, profile z → ∀ f, z f = 1 → column A f ≤ ratio A z := by
    intro z hz f hzf
    apply peak_le
    intro i
    refine le_trans ?_ (le_peak (row A z) i)
    have h : ∀ g ∈ (univ : Finset F), 0 ≤ A i g * z g :=
      fun g _ => mul_nonneg (ha i g) (hz.1 g).1.le
    simpa only [row, hzf, mul_one] using single_le_sum h (mem_univ f)
  have lb : ∀ z, profile z → m ≤ ratio A z := by
    intro z hz
    obtain ⟨f, h⟩ := hz.2
    exact (hm.2 ⟨f, rfl⟩).trans (bound z hz f h)
  constructor
  · constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact lb z hz
    · intro y hy
      apply le_of_not_gt
      intro h
      obtain ⟨f, hf⟩ := hm.1
      have hc : column A f < (y+m)/2 := by linarith
      obtain ⟨z, hz, hle⟩ := capFocus A ha _ f hc.le (by
        intro i hi
        have hi' : A i f < (y+m)/2 := (le_peak (fun j => A j f) i).trans_lt hc
        exact (hi'.ne hi).elim)
      have hzy : y ≤ ratio A z := hy ⟨z, hz, rfl⟩
      linarith
  · constructor
    · rintro ⟨z, hz, htop⟩
      obtain ⟨f, hf⟩ := hz.2
      refine ⟨f, le_antisymm ((bound z hz f hf).trans htop.le) (hm.2 ⟨f, rfl⟩), ?_⟩
      intro i hi g hg
      have hni : row A z i ≤ m := (le_peak (row A z) i).trans htop.le
      unfold row at hni
      rw [← add_sum_erase _ _ (mem_univ f), hf, mul_one, hi] at hni
      have aux : A i g * z g ≤ ∑ j ∈ univ.erase f, A i j * z j :=
        single_le_sum (fun j _ => mul_nonneg (ha i j) (hz.1 j).1.le)
          (mem_erase.mpr ⟨hg, mem_univ g⟩)
      by_contra hne
      linarith [mul_pos (lt_of_le_of_ne (ha i g) (Ne.symm hne)) (hz.1 g).1]
    · rintro ⟨f, he, ht⟩
      obtain ⟨z, hz, hle⟩ := capFocus A ha m f he.le ht
      exact ⟨z, hz, le_antisymm hle (lb z hz)⟩

end PathComparison
