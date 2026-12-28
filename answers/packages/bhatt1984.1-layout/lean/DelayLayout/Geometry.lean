module

public import DelayLayout.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

/-- Contrast of the two half slopes. `lem:chord` -/
theorem chord (a b c : ℝ) :
    ∑ i : Fin 4, (halves (b-a) (c-b) i - (c-a)/2)^2 = 4 * (b - (a+c)/2)^2 := by
  rw [Fin.sum_univ_four]
  norm_num [halves]
  ring

/-- Fit an affine function through the centre using both diagonals. `lem:fit` -/
theorem fit {a b c d m e : ℝ} (h₁ : |m - (a+d)/2| ≤ e)
    (h₂ : |m - (b+c)/2| ≤ e) :
    ∃ v w : ℝ, |a - (m-v-w)| ≤ e ∧ |b - (m+v-w)| ≤ e ∧
      |c - (m-v+w)| ≤ e ∧ |d - (m+v+w)| ≤ e := by
  refine ⟨(d-a+b-c)/4, (d-a-b+c)/4, ?_⟩
  simp only [abs_le] at h₁ h₂ ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Transfer endpoint error bounds to a midpoint. `lem:midpoint` -/
theorem midpoint {a b c A C e t : ℝ} (ha : |a-A| ≤ e) (hc : |c-C| ≤ e)
    (hb : |b-(a+c)/2| ≤ t) : |b-(A+C)/2| ≤ e+t := by
  simp only [abs_le] at ha hc hb ⊢
  constructor <;> linarith

/-- A parallel path outside the owner set meets the segment. `lem:crossing` -/
theorem crossing {Y : Type} (lo hi owner : Finset Y)
    (hcount : (lo ∪ hi).card + 1 < lo.card + hi.card) (hone : owner.card ≤ 1)
    (x y : Y → ℝ → ℝ) {a r : ℝ} (hr : 5*a < r)
    (hc : ∀ i ∈ lo ∩ hi, ContinuousOn (y i) (Set.Icc 0 1))
    (hends : ∀ i ∈ lo ∩ hi, y i 0 < 0 ∧ 0 < y i 1)
    (hstart : ∀ i ∈ lo ∩ hi, |x i 0| ≤ 2*a)
    (htravel : ∀ i ∈ lo ∩ hi, ∀ t ∈ Set.Icc (0 : ℝ) 1, |x i t - x i 0| ≤ 3*a) :
    ∃ i ∈ lo ∩ hi, i ∉ owner ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, |x i t| < r ∧ y i t = 0 := by
  have hsmall : owner.card < (lo ∩ hi).card := by
    have := card_union_add_card_inter lo hi
    omega
  obtain ⟨i, hi', hout⟩ := exists_mem_notMem_of_card_lt_card hsmall
  obtain ⟨hl, hu⟩ := hends i hi'
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one (hc i hi')
    (Set.mem_Icc.mpr ⟨hl.le, hu.le⟩)
  refine ⟨i, hi', hout, t, ht, ?_, hzero⟩
  have h₁ := abs_le.mp (hstart i hi')
  have h₂ := abs_le.mp (htravel i hi' t ht)
  rw [abs_lt]
  constructor <;> linarith

end DelayLayout
