module

public import RankTilt.Components

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem numerator_lower (m ℓ p h e P Q T : ℝ) (hm : 0 < m)
    (hl : 1 ≤ ℓ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e)
    (hP : |P + ℓ^2*h| ≤ 2*(m*ℓ)*p^2*e)
    (hQ : |Q| ≤ ℓ^2*h + 2*m*ℓ^2*p^2*e)
    (hT : |T| ≤ 2*m*ℓ^2*p^3*e) :
    (2*ℓ*p-1)*ℓ^2*h - ℓ^2*h - 10*m*ℓ^2*p^2*e ≤
      (1-2*ℓ*p)*P+(1-p)*Q-T := by
  have hl' : 0 ≤ ℓ := by linarith
  have hh : |1-2*ℓ*p| ≤ 3*ℓ := by
    rw [abs_le]
    constructor <;> nlinarith
  have h₁ : -(3*ℓ*(2*(m*ℓ)*p^2*e)) ≤ (1-2*ℓ*p)*(P+ℓ^2*h) := by
    apply (neg_le_neg (mul_le_mul hh hP (abs_nonneg _) (by positivity))).trans
    rw [← abs_mul]
    exact neg_abs_le _
  have h₂ : -(ℓ^2*h + 2*m*ℓ^2*p^2*e) ≤ (1-p)*Q := by
    apply (neg_le_neg hQ).trans
    have ha : |(1-p)*Q| ≤ |Q| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp')]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    exact (abs_le.mp ha).1
  have h₃ : T ≤ 2*m*ℓ^2*p^2*e := by
    apply (le_abs_self _).trans (hT.trans _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hp')
        (by positivity)) he
  linear_combination h₁ + h₂ + h₃

private theorem coefficient_lower (m ℓ t z h e : ℝ) (hm : 0 < m) (hl : 1 ≤ ℓ)
    (ht : 1 ≤ t) (hz : 0 ≤ z) (hu : z ≤ 3/4) (hk : 0 ≤ h) (he : 0 ≤ e) :
    (ℓ^3/m * (h/t) - 8*ℓ^2*(h/t^2) - 40*(ℓ^2/m)*e) * (t*(2*t-1)*(1-z)) ≤
      (2*ℓ*(t/m)-1)*ℓ^2*h - ℓ^2*h - 10*m*ℓ^2*(t/m)^2*e := by
  let d := t*(2*t-1)*(1-z)
  have ht' : 0 < t := by linarith
  have hl' : 0 ≤ ℓ := by linarith
  have hd : t^2/4 ≤ d := by
    unfold d
    nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-z by linarith)
      (show 0 ≤ t*(2*t-1) by nlinarith)]
  have hd' : d ≤ 2*t^2 := by
    unfold d
    nlinarith [mul_nonneg hz (show 0 ≤ t*(2*t-1) by nlinarith)]
  have hm' := mul_le_mul_of_nonneg_left hd' (show 0 ≤ ℓ^3/m*(h/t) by positivity)
  have hn := mul_le_mul_of_nonneg_left hd (show 0 ≤ 8*ℓ^2*(h/t^2)+40*(ℓ^2/m)*e by positivity)
  calc
    _ ≤ ℓ^3/m*(h/t)*(2*t^2) - (8*ℓ^2*(h/t^2)+40*(ℓ^2/m)*e)*(t^2/4) := by
      unfold d at hm' hn
      linear_combination hm' + hn
    _ = _ := by field_simp; ring

variable {V : Type} [Fintype V] {m ℓ t : ℕ} [Nonempty (Fin m ≃ V)]
variable {H L R : V → Finset V} {a z : ℝ}

private theorem log_lower (F : (Fin m ≃ V) → ℝ) (ht : t ∈ Ioc 0 m)
    (hz : z ≤ 3/4) (hm : mean F 0 (obstructionRatio H L R t) = z)
    (hv : ∀ π : Fin m ≃ V, obstructionRatio H L R t π < 1) :
    0 ≤ z ∧ -Real.log (1-z) + offset F 1 (obstruction H L R t) / denominator t z ≤
      mean F 1 (fun π => -Real.log (1-obstructionRatio H L R t π)) := by
  have hp : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have hn (π : Fin m ≃ V) : 0 ≤ obstructionRatio H L R t π :=
    div_nonneg (obstruction_nonneg _ _ _ _ _) (mul_nonneg (by positivity) (by linarith))
  have hg (π : Fin m ≃ V) : -Real.log (1-z) + gainSlope z * (obstructionRatio H L R t π - z) ≤
      -Real.log (1-obstructionRatio H L R t π) := by
    have hx := (gainRemainder (obstructionRatio H L R t π) z).1
    have he : gain z = -Real.log (1-z) := by rw [gain,ite_eq_left hz]
    rw [he] at hx
    linarith [(gainBounds _ (hn π) (hv π)).2.1]
  refine ⟨hm ▸ mean_nonneg hn,?_⟩
  apply le_of_eq_of_le _ (mean_mono F 1 hg)
  rw [mean_add,mean_const,mean_scale,mean_sub,mean_const,gainSlope,min_eq_left hz]
  congr 1
  rw [← hm,denominator,div_mul_eq_div_div,one_div,inv_mul_eq_div]
  unfold obstructionRatio
  rw [mean_div,mean_div,offset,sub_div]

theorem kernel_offset_lower (h : pairSplit ℓ H L R)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (ht : t ∈ Ioc 0 m)
    (hz : z ≤ 3/4) (hm : mean (pairExponent m H ((ℓ:ℝ)/m)) 0 (obstructionRatio H L R t) = z)
    (hv : ∀ π : Fin m ≃ V, obstructionRatio H L R t π < 1) :
    let F := pairExponent m H ((ℓ:ℝ)/m)
    (-Real.log (1-z)) + ((ℓ:ℝ)^3/m * (kernel m t/t)
      - 8*(ℓ:ℝ)^2*(kernel m t/(t:ℝ)^2)
      - 40*((ℓ:ℝ)^2/m)*pairError m (2*ℓ) t ((ℓ:ℝ)/m)) ≤
        mean F 1 (fun π => -Real.log (1-obstructionRatio H L R t π)) := by
  let F := pairExponent m H ((ℓ:ℝ)/m)
  have hm' : 0 < m := by have := hr.1; omega
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm'
  have hl : (1:ℝ) ≤ ℓ := Nat.one_le_cast.mpr (by have := hr.2.1; omega)
  have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have hk := (kernel_upper hm' (mem_Ioc.mp ht).2).1
  have he := pairError_nonneg m (2*ℓ) t hr.2.2.1
  obtain ⟨hz',hx⟩ := log_lower F ht hz hm hv
  have hP := adjacent_offset h.1 hr (b:=1) ⟨zero_le_one,le_rfl⟩ ht
  have hQ := outer_offset h hr ht
  have hT := triple_offset h hr ht
  have hw : (ℓ:ℝ)/m * (m*ℓ) = (ℓ:ℝ)^2 := by field_simp
  rw [one_mul,hw] at hP
  rw [hw] at hQ
  apply le_trans _ hx
  apply add_le_add le_rfl
  rw [le_div_iff₀ (denominator_pos (mem_Ioc.mp ht).1 hz),obstruction_offset _ h ht]
  exact (coefficient_lower m ℓ t z _ _ hp hl ht' hz' hz hk he).trans
    (numerator_lower m ℓ ((t:ℝ)/m) _ _ _ _ _ hp hl (by positivity)
      (probability_le (mem_Ioc.mp ht).2 hm') he hP hQ hT)


end RankTilt
