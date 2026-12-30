module

public import MayerRatios.FrontLog
public import MayerRatios.FrontExterior
public import MayerRatios.FrontCover
public import MayerRatios.FrontSpread
public import MayerRatios.FrontDonate

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

open Shore
variable {L h : ℝ} {z : ℂ}

lemma flatMass (ha : Region A) (s : ℝ) :
    (∫ x, flat A s x) = s * volume.real A := by
  unfold flat mask
  rw [integral_const_mul,integral_indicator ha.meas]
  simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]

lemma flatGrand (f : Space d → ℝ) (A : Set (Space d)) (s : ℝ) (z : ℂ) :
    grand f (flat A s) z = gasSum f A (s*z) := by
  refine tsum_congr fun n => ?_
  have hc : Fields.coeff f (flat A s) n = s^n * gasCoeff f A n := by
    unfold Fields.coeff weighted flat gasCoeff
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc,
      integral_const_mul,mul_div_assoc]
    rfl
  rw [hc,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  ring

lemma flat_sum {E : Set (Space d)} (hs : E ⊆ A) (s : ℝ) :
    flat (A \ E) s + flat E s = flat A s := by
  ext x
  by_cases hx : x ∈ E
  · simp [flat,hx,hs hx]
  by_cases hy : x ∈ A <;> simp [flat,hx,hy]

lemma compare (hf : Repulsive f) (ha : Region A) {E : Set (Space d)}
    (he : MeasurableSet E) (hsub : E ⊆ A) (hs : 0 < s) (hm : 0 < M)
    (hc : controlled f ((A \ E).indicator fun _ => s) M) (hz : ‖z‖ ≤ s) :
    gasSum f (A \ E) z ≠ 0 ∧
    ‖gasSum f A z‖ ≤ ‖gasSum f (A \ E) z‖ *
      Real.exp (s * Real.exp (s*M*mass f) * volume.real E) := by
  let B := A \ E
  have hb : Region B := ha.diff he
  have he' := ha.subset he hsub
  have hB : flat B s = B.indicator (fun _ => s) := by
    ext x
    by_cases hx : x ∈ B <;> simp [flat,hx]
  rw [← hB] at hc
  have hfield := hb.flat hs.le
  have hsoft : mild (flat B s) := ⟨hfield.meas,hfield.nonneg,s,flat_le B hs.le⟩
  let w := z / (s : ℂ)
  have hw : ‖w‖ ≤ 1 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le,div_le_one hs]
    exact hz
  have hw' : (s:ℂ)*w = z := mul_div_cancel₀ _ (by exact_mod_cast hs.ne')
  have h := exterior hf hfield (he'.flat hs.le) hw (norm_nonneg _) (Real.exp_pos _)
    (dampBound hf hfield hs.le (flat_le B hs.le) hm.le hc hw)
  dsimp [B] at h
  rw [flat_sum hsub,flatGrand,flatGrand,hw',flatMass he',← mul_assoc,mul_comm _ s] at h
  refine ⟨?_,h⟩
  have h₀ := grand_exp hf hfield hsoft hc hw
  rw [flatGrand,hw'] at h₀
  exact h₀.trans_ne (Complex.exp_ne_zero _)

lemma lacks (A : Set (Space d)) (L h : ℝ) :
    ∀ x ∈ A \ centres A L h, h ≤ volume.real (Metric.closedBall x L \ (A \ centres A L h)) := by
  intro x hx
  have h₁ : h ≤ volume.real (Metric.closedBall x L \ A) :=
    le_of_not_gt fun hlt => hx.2 ⟨hx.1,hlt⟩
  exact h₁.trans (measureReal_mono (Set.sdiff_subset_sdiff_right Set.sdiff_subset)
    (measure_ne_top_of_subset Set.sdiff_subset (measure_closedBall_lt_top.ne)))

end
end MayerRatios.Front
