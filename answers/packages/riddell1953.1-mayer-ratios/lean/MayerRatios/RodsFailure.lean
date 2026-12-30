module

public import MayerRatios.RodsCollapse
public import MayerRatios.RodsAtom

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Triples

variable {τ : Measure ℝ}

lemma violation (ht : Thresholds 1 τ) (hc : ¬ LogGaps τ) :
    ∃ x h : ℝ, 1 ≤ x ∧ 0 < h ∧ h < 1 ∧ 0 < allowed τ x ∧
      allowed τ (x+h)^2 < allowed τ x * allowed τ (x+2*h) := by
  unfold LogGaps at hc
  push Not at hc
  obtain ⟨x,h,hh,hn⟩ := hc
  have := ht.law
  have hr := pos_of_mul_pos_left ((sq_nonneg _).trans_lt hn)
    (show 0 ≤ allowed τ (x+2*h) from measureReal_nonneg)
  have hx : 1 ≤ x := le_of_not_gt (fun h => hr.ne' (excluded ht h))
  refine ⟨x,h,hx,hh,?_,hr,hn⟩
  by_contra! hw
  rw [free ht (by linarith : 2 ≤ x+h),free ht (by linarith : 2 ≤ x+2*h),one_pow,mul_one] at hn
  exact hn.not_ge ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

lemma facing_nonneg {x h d a t : ℝ} (ha : 0 < a) (hp : 0 < t) :
    ∀ p ∈ facing x h d a t, 0 ≤ p.2 := by
  simp only [facing,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp <;> positivity

/-- Failure of log concavity is witnessed by an atomic measure on facing triples. -/
theorem facingObstruction {τ : Measure ℝ} (ht : Thresholds 1 τ) (hc : ¬ LogGaps τ) :
    ∃ x h d t : ℝ, 1 ≤ x ∧ 0 < h ∧ h < 1 ∧ 1 ≤ d ∧ d < 1+h ∧
      0 < allowed τ d ∧ 0 < t ∧
      ∃ z : ℂ, 0 < z.im ∧ grand (atSites (facing x h d (allowed τ d) t)) τ none z = 0 := by
  obtain ⟨x,h,hx,hh,hw,hr,hn⟩ := violation ht hc
  let d := 1+h/2
  have hd : 1 < d := by dsimp [d]; linarith
  have hl : d < 1+h := by dsimp [d]; linarith
  have := ht.law
  have ha : 0 < allowed τ d :=
    lt_of_lt_of_le (ENNReal.toReal_pos (ht.support d hd).ne' (measure_ne_top _ _))
      (measureReal_mono Set.Iio_subset_Iic_self)
  obtain ⟨t,hp,z,hz,he⟩ := Collapse.exists_bad ha hr measureReal_nonneg measureReal_nonneg hn
  refine ⟨x,h,d,t,hx,hh,hw,hd.le,hl,ha,hp,z,hz,?_⟩
  rw [(sitesIntegral ht _ (facing_nonneg ha hp)).2,
    Collapse.scale ht hx hh hw hd.le hl hp]
  exact mul_eq_zero.mpr (Or.inr he)

end
end MayerRatios.Rods
