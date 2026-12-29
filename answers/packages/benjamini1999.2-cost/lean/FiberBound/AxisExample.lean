module

public import FiberBound.AxisCriterion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Triple

def A₀ : Finset ℕ := {0,1,3}

lemma spaced {T : Set ℤ} (hp : packing A₀ T) {x y : ℤ} (hx : x ∈ T) (hy : y ∈ T) :
    x < y → x+4 ≤ y := by
  have no (i j : ℕ) (hi : i ∈ A₀) (hj : j ∈ A₀)
      (hne : i ≠ j) : x+i ≠ y+j := fun h =>
    hne (hp (x+i) i hi j hj (by simpa) (by rw [h]; simpa))
  have h₁ := no 1 0 (by simp [A₀]) (by simp [A₀]) (by decide)
  have h₂ := no 3 1 (by simp [A₀]) (by simp [A₀]) (by decide)
  have h₃ := no 3 0 (by simp [A₀]) (by simp [A₀]) (by decide)
  omega

lemma gap {T : Set ℤ} (hp : packing A₀ T) :
    ¬ ∀ i ∈ range 4, hit A₀ T i := by
  intro h
  have ht (i : ℕ) (hi : i < 4) :
      ∃ x ∈ T, x = (i:ℤ) ∨ x = (i:ℤ)-1 ∨ x = (i:ℤ)-3 := by
    obtain ⟨k,hk,hh⟩ := h i (mem_range.mpr hi)
    simp [A₀] at hk
    exact ⟨_,hh,by omega⟩
  obtain ⟨a,ha,ha'⟩ := ht 0 (by decide)
  obtain ⟨b,hb,hb'⟩ := ht 1 (by decide)
  obtain ⟨c,hc,hc'⟩ := ht 2 (by decide)
  obtain ⟨d,hd,hd'⟩ := ht 3 (by decide)
  have hab := spaced hp ha hb
  have hac := spaced hp ha hc
  have had := spaced hp ha hd
  have hbc := spaced hp hb hc
  have hbd := spaced hp hb hd
  have hcd := spaced hp hc hd
  have hba := spaced hp hb ha
  have hca := spaced hp hc ha
  have hda := spaced hp hd ha
  have hcb := spaced hp hc hb
  have hdb := spaced hp hd hb
  have hdc := spaced hp hd hc
  omega

def starts := {x : ℤ | x%4 = 0}

lemma pack : packing A₀ starts := by
  intro x i hi j hj hx hy
  simp [A₀,starts] at hi hj hx hy
  omega

lemma periodic : repeats starts 4 := by
  intro x
  simp [starts]

lemma density : covered A₀ starts 4 = 3/4 := by
  rw [Selection.covered_sum]
  simp only [sum_range_succ]
  norm_num [hit,A₀,starts]

end Triple

open Triple

/-- Companion Corollary 25 `cor:rankTwo`.
The spacing obstruction for the triple gives bounds 5 and 57/10. -/
theorem rankTwo :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      5 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 57/10 ∧ (b:ℝ) < 6 := by
  have h₀ : 0 ∈ A₀ := by simp [A₀]
  have h₁ : A₀.gcd id = 1 := by decide
  have hc : A₀.card = 3 := by simp [A₀]
  have hg := axisGraph A₀ h₀ h₁
  obtain ⟨b,hb,hp,hf,_⟩ := tilingCriterion A₀ h₀ h₁
  refine ⟨hg.1.1,by have h := hg.2; norm_num [hc] at h; exact h,?_,?_,?_,b,hb,?_⟩
  · rintro ⟨T,ht,hh⟩
    exact gap ht (fun _ _ => hh _)
  · have h := (axisFinite A₀ h₀ h₁).2
    norm_num [hc] at h
    exact h
  · norm_num [hc] at hf
    exact hf
  have hl := atPeriodic h₀ hp pack 4 (by decide) periodic
  have hu := atSup h₀ h₁ hb 4 (by decide) ((((4:ℕ):ℝ)-1)/4)
    (fun T ht => misses (gap ht))
  rw [density] at hl
  norm_num [hc] at hl hu
  refine ⟨by linarith, by linarith, by linarith⟩

end Axis

end FiberBound
