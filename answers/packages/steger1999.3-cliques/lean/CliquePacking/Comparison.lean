module

public import CliquePacking.Defs

@[expose] public section
open Finset
open Filter
open scoped Classical
noncomputable section

namespace CliquePacking

variable {V : Type}

/-- Bound the cost of a saturated residual from its energy. See `lem:residual`. -/
theorem residual (d θ K q w : ℝ) (hd : 0 < d) (hθ : 0 < θ)
    (hq : 1 ≤ q) (hw : 0 ≤ w)
    (he : (2*q-d*θ)^2 + 2*w ≤ K*d) (hs : 16*Real.exp 4*K ≤ d*θ^2) :
    2*Real.exp 4*w ≤ budget q := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((show 0 ≤ (2*q-d*θ)^2 + 2*w by positivity).trans he) hd
  have h1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hk := mul_le_mul_of_nonneg_right hs hd.le
  have hb : 16*K*d ≤ (d*θ)^2 := by
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hK hd.le)]
  have hc : d*θ ≤ 4*q := by
    by_contra! h
    linarith only [hb,he,hw,sq_nonneg (d*θ),mul_pos (sub_pos.mpr h)
      (show 0 < 3*d*θ-4*q by linarith)]
  have hq' := pow_le_pow_left₀ (show 0 ≤ d*θ by positivity) hc 2
  unfold budget
  nlinarith only [hq',hk,mul_le_mul_of_nonneg_left
    (show 2*w ≤ K*d by linarith [sq_nonneg (2*q-d*θ)]) (Real.exp_pos 4).le,
    mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq)]

/-- A factor of two at a single step controls the gap of the products. See `lem:clip`. -/
theorem clip {T : Type} (s : Finset T) (u v : T → ℝ) (i : T) (hi : i ∈ s)
    (h : ∀ j ∈ s, 0 ≤ u j ∧ u j ≤ v j) (h₂ : 2*u i ≤ v i) :
    (∏ j ∈ s, v j) ≤ 2*((∏ j ∈ s, v j) - ∏ j ∈ s, u j) := by
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ u hi]
  have h1 := prod_le_prod₀ (s := s.erase i) (fun j hj => (h j (mem_of_mem_erase hj)).1)
    (fun j hj => (h j (mem_of_mem_erase hj)).2)
  have hn := prod_nonneg (s := s.erase i) (fun j hj => (h j (mem_of_mem_erase hj)).1)
  linarith only [mul_le_mul h₂ h1 hn ((h i hi).1.trans (h i hi).2)]

/-- Add disjoint contributions to the smooth mass. See `thm:packing`. -/
theorem packing {Ω C : Type} [Fintype Ω] (B : Finset C)
    (H : C → Ω → Prop) [∀ i, DecidablePred (H i)]
    (g f : Ω → ℝ) (L : ℝ) (h : ∀ x, f x ≤ g x)
    (hd : ∀ i ∈ B, ∀ j ∈ B, ∀ x, H i x → H j x → i = j)
    (hb : ∀ i ∈ B, L ≤ ∑ x, if H i x then 2*(g x-f x) else 0) :
    (∑ x, f x) + B.card * L/2 ≤ ∑ x, g x := by
  have h₁ (x : Ω) :
      (∑ i ∈ B, if H i x then 2*(g x-f x) else 0) ≤ 2*(g x-f x) := by
    by_cases hp : ∃ i ∈ B, H i x
    · obtain ⟨i,hi,hx⟩ := hp
      rw [sum_eq_single_of_mem i hi, ite_eq_left hx]
      intro j hj hn
      exact ite_eq_right fun h' => hn (hd j hj i hi x h' hx)
    push Not at hp
    rw [sum_eq_zero fun i hi => ite_eq_right (hp i hi)]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h x))
  have hh := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,sum_comm] at hh
  have ht := hh.trans (sum_le_sum (fun x _ => h₁ x))
  rw [← mul_sum,sum_sub_distrib] at ht
  linarith

/-- A linear number of cliques absorbs one power of the degree. See `lem:shift`. -/
theorem shift (θ c d t : ℝ) (hθ : 0 < θ) (hd : 0 < d) :
    d * Real.exp (θ*(t-c^2*Real.log d)) =
      Real.exp (θ*(t-(c^2-1/θ)*Real.log d)) := by
  rw [← Real.exp_log hd, Real.log_exp, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The single-clique surplus vanishes while the packed ratio diverges. See `cor:band`. -/
theorem band (θ c α K C : ℝ) (hθ : 0 < θ) (hC : 0 < C)
    (hl : c^2-1/θ < α) (hu : α < c^2)
    (d t w : ℕ → ℝ) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (ht : ∀ᶠ i in Filter.atTop, |t i-α*Real.log (d i)| ≤ K)
    (hw : ∀ᶠ i in Filter.atTop, C*d i * Real.exp (θ*(t i-c^2*Real.log (d i))) ≤ w i) :
    Filter.Tendsto (fun i => t i-c^2*Real.log (d i)) Filter.atTop Filter.atBot ∧
      Filter.Tendsto w Filter.atTop Filter.atTop := by
  have hl' : 0 < θ*(α-(c^2-1/θ)) := mul_pos hθ (sub_pos.mpr hl)
  have hlog := Real.tendsto_log_atTop.comp hd
  constructor
  · apply tendsto_atBot.2
    intro b
    filter_upwards [ht,hlog.eventually_ge_atTop ((K-b)/(c^2-α))] with i hi h
    dsimp only [Function.comp_apply] at h
    linarith only [(abs_le.mp hi).2,(div_le_iff₀ (sub_pos.mpr hu)).mp h]
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht,hw,hd.eventually_gt_atTop 0,
    hlog.eventually_ge_atTop ((Real.log (|b|+1)-Real.log C+θ*K)/(θ*(α-(c^2-1/θ))))]
    with i hi hg hp hh
  dsimp only [Function.comp_apply] at hh
  refine le_trans ?_ hg
  rw [mul_assoc,shift _ _ _ _ hθ hp,← Real.exp_log hC,← Real.exp_add]
  have hlb : b ≤ Real.exp (Real.log (|b|+1)) := by
    rw [Real.exp_log (by positivity)]
    linarith [le_abs_self b]
  exact hlb.trans (Real.exp_le_exp.mpr (by
    linarith only [(div_le_iff₀ hl').mp hh,mul_le_mul_of_nonneg_left (abs_le.mp hi).1 hθ.le]))

end CliquePacking
