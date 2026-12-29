module

public import EdgeOrders.GridGain

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Grid

variable {n d m : ℕ}

theorem reverse (m : ℕ) (g : ℝ → ℝ) :
    (∑ t ∈ Ioc 0 m, g (y m t)) = ∑ i ∈ range m, g (i/(m:ℝ)) := by
  refine sum_bij (fun t _ => m-t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hj
    omega
  · intro i hi
    have h := mem_range.mp hi
    exact ⟨m-i,mem_Ioc.mpr (by omega),by omega⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [y, Nat.cast_sub h₂]
  congr 1
  field_simp

theorem even_grid (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    (∑ t ∈ Ioc 0 m, f (rho n d * y m t)) = left n m := by
  obtain ⟨hn,hp,_,_⟩ := shape hd hs
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hm : 0 < (m:ℝ) := by
    have := (size_bounds hd hs he).1
    exact Nat.cast_pos.mpr (by omega)
  rw [reverse m (fun r => f (rho n d * r)),left]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  unfold rho
  field_simp
  linear_combination (i:ℝ) * he'

private theorem poly_sum_exact (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := rho n d
    (∑ t ∈ Ioc 0 m, poly n d (y m t)) + 1/4 + d*ρ/3 =
      (1-1/(2*(d:ℝ))+ρ*(1-1/(3*(m:ℝ))))/n := by
  have hn := (shape hd hs).1
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ := (size_bounds hd hs he).1
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  dsimp only
  rw [reverse m (poly n d)]
  unfold poly
  simp only [div_eq_mul_inv,mul_pow,←sum_mul,sum_sub_distrib,←mul_sum,
    sum_const,card_range,nsmul_eq_mul,sum_index,sum_square]
  field_simp
  linear_combination (m * (36+48*d*rho n d)) * he'

theorem poly_sum (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := rho n d
    |(∑ t ∈ Ioc 0 m, poly n d (y m t)) + 1/4 + d*ρ/3| ≤ 2*ρ := by
  obtain ⟨hn,hp,hr,hc⟩ := shape hd hs
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hm : (4:ℝ) ≤ m := by exact_mod_cast (size_bounds hd hs he).1
  have h₁ : 1/(2*(d:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₂ : 1/(3*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₃ : 0 ≤ 1/(2*(d:ℝ)) := by positivity
  have h₄ : 0 ≤ 1/(3*(m:ℝ)) := by positivity
  have h₅ : 1/(n:ℝ) ≤ rho n d := by
    unfold rho
    rw [div_le_div_iff₀ hn hp]
    nlinarith
  dsimp only
  rw [poly_sum_exact hd hs he,abs_div,abs_of_pos hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₅ (show (0:ℝ) ≤ 2 by norm_num))
  rw [←mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [abs_le]
  constructor <;> nlinarith

theorem rho_correction (hd : 2 ≤ d) (hs : 2*d ≤ n) :
    |(d:ℝ)^2/(12*n) - d * rho n d/12| ≤ rho n d := by
  obtain ⟨hn,hp,hr,_⟩ := shape hd hs
  have h₁ : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have h₂ : (d:ℝ)^2/(12*n)-d*rho n d/12 = -(d*rho n d/(12*n)) := by
    unfold rho
    field_simp
    ring
  rw [h₂,abs_neg,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  nlinarith

end Grid
open Grid

/-- Cancellation of the regular pairing and log gain terms with explicit finite errors. -/
theorem gridDeficit (n d m : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := (d:ℝ)/(n-1:ℝ)
    |Real.log (regularScale n d m) + meanLog m d + (d:ℝ)^2/(12*n)| ≤
      200 * ρ * (1 + ∑ t ∈ Ioc 0 m, 1/(t:ℝ)) + 10 * d * ρ^2 := by
  have h₀ := (shape hd hs).2.2.1
  have h₁ := scale_error hd hs he
  have h₂ := grid_error_sum hd hs he
  have h₃ := poly_sum hd hs he
  have h₄ := rho_correction hd hs
  dsimp only at h₁ h₂ h₃
  rw [even_grid hd hs he] at h₂
  have h₅ : 0 ≤ rho n d * ∑ t ∈ Ioc 0 m, 1/(t:ℝ) :=
    mul_nonneg h₀.le (sum_nonneg (fun t _ => by positivity))
  have h₆ : 0 ≤ d * rho n d^2 := by positivity
  rw [abs_le] at h₁ h₂ h₃ h₄
  change |_ + meanLog m d + _| ≤ 200 * rho n d * _ + 10 * d * rho n d^2
  rw [abs_le]
  constructor <;> linarith

end EdgeOrders
