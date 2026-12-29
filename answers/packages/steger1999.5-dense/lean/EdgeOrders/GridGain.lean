module

public import EdgeOrders.GridRatio

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Grid

variable {n d m t : ℕ}

private theorem difference (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) (r : ℝ) :
    let w := rho n d * r
    v m d r - w = (1-w-2*r-(1-r)/d)/n := by
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hn := (shape hd hs).1
  have hp := (shape hd hs).2.1
  have hl : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold v rho
  rw [← he']
  field_simp
  ring

private theorem polynomial_error {r ρ n d : ℝ} (hd : 2 ≤ d) (hn : 0 < n)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hp : 0 ≤ ρ) (hp' : ρ ≤ 3/4) :
    |((1-ρ*r-2*r-(1-r)/d)/n)/(1-ρ*r)-(1-2*r-(1-r)/d-2*ρ*r^2)/n| ≤
      (8*ρ^2+4*ρ/d)/n := by
  have hz := mul_le_of_le_one_right hp hr'
  have hw : 1/4 ≤ 1-ρ*r := by linarith
  have hw' : 0 < 1-ρ*r := by linarith
  have ho : 0 ≤ 1-r := by linarith
  have h₁ :
      ((1-ρ*r-2*r-(1-r)/d)/n)/(1-ρ*r)-(1-2*r-(1-r)/d-2*ρ*r^2)/n =
      -((2*ρ^2*r^3+ρ*r*(1-r)/d)/(1-ρ*r)/n) := by
    field_simp
    ring
  rw [h₁,abs_neg,abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [div_le_iff₀ hw']
  have h₂ : r^3 ≤ 1 := pow_le_one₀ hr hr'
  have h₃ : r*(1-r) ≤ 1 := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 8*ρ^2+4*ρ/d by positivity)
  have h₅ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hp)
    (show 0 ≤ d by linarith)
  linear_combination h₄ + h₅ + 2*ρ^2*h₂

private theorem first_order {r : ℝ} (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    |f (v m d r) - f (rho n d * r) - poly n d r| ≤
      144/(n:ℝ)^2 + (8*rho n d^2 + 4*rho n d/d)/n := by
  obtain ⟨hn,_,hp,hc⟩ := shape hd hs
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hv := v_bounds hd hs he hr hr'
  have hw := mul_le_of_le_one_right hp.le hr'
  have he' := difference hd hs he r
  have h₀ : |v m d r - rho n d * r| ≤ 3/(n:ℝ) := by
    rw [he',abs_div,abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    have h₁ : 0 ≤ (1-r)/d := div_nonneg (by linarith) (by positivity)
    have h₂ : (1-r)/d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  have h₁ := tangent_error (hv.2.trans hc) (hw.trans hc)
  have h₂ : 16*(v m d r - rho n d * r)^2 ≤ 144/(n:ℝ)^2 := by
    rw [show 144/(n:ℝ)^2 = 16*(3/(n:ℝ))^2 by ring]
    rw [←sq_abs]
    gcongr
  have h₃ := polynomial_error hd' hn hr hr' hp.le hc
  rw [←he'] at h₃
  exact (abs_sub_le _ ((v m d r-rho n d*r)/(1-rho n d*r)) _).trans
    (add_le_add (h₁.trans h₂) h₃)

theorem gain_step (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : t ∈ Ioc 0 m) :
    |f (meanRatio m d t) - f (rho n d * y m t) - poly n d (y m t)| ≤
      32*rho n d*(1/(t:ℝ)) + (144/(n:ℝ)^2 + (8*rho n d^2 + 4*rho n d/d)/n) := by
  have hm := (size_bounds hd hs he).1
  obtain ⟨hy,hy'⟩ := y_bounds (by omega : 0 < m) ht
  have hc := (shape hd hs).2.2.2
  have hu := log_lipschitz ((ratio_cap hd hs he ht).2.trans hc)
    ((v_bounds hd hs he hy hy').2.trans hc)
  have h₁ := ratio_approx hd hs he ht
  have hv := first_order hd hs he hy hy'
  have h₂ : |(f (meanRatio m d t)-f (rho n d*y m t)) -
      (f (v m d (y m t)) - f (rho n d*y m t))| ≤ 32*rho n d*(1/(t:ℝ)) := by
    rw [sub_sub_sub_cancel_right]
    linear_combination hu + 4*h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ hv)

theorem grid_error_sum (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := rho n d
    |meanLog m d - (∑ t ∈ Ioc 0 m, f (ρ*y m t)) -
       (∑ t ∈ Ioc 0 m, poly n d (y m t))| ≤
      32*ρ*(∑ t ∈ Ioc 0 m, 1/(t:ℝ)) + 74*ρ + 4*d*ρ^2 := by
  obtain ⟨hn,hp,_,_⟩ := shape hd hs
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hb : (d:ℝ)/n ≤ rho n d := div_le_div_of_nonneg_left hd'.le hp (by linarith)
  have ha := sum_le_sum (fun t ht => gain_step hd hs he (t:=t) ht)
  have ha' := (abs_sum_le_sum_abs _ _).trans ha
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,
    Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at ha'
  dsimp only
  refine ha'.trans ?_
  have hh : (m:ℝ) = n*(d:ℝ)/2 := by linarith
  rw [hh]
  have h₀ : n*(d:ℝ)/2 * (144/(n:ℝ)^2 + (8*rho n d^2 + 4*rho n d/d)/n) =
      72*((d:ℝ)/n)+2*rho n d + 4*d*rho n d^2 := by field_simp; ring
  rw [h₀]
  linarith

end Grid
end EdgeOrders
