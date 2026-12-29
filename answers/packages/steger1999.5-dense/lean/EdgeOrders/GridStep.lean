module

public import EdgeOrders.GridScale
public import EdgeOrders.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Grid

def f (x : ℝ) : ℝ := -Real.log (1-x)

def rho (n d : ℕ) : ℝ := (d:ℝ)/(n-1:ℝ)

def left (n m : ℕ) : ℝ := ∑ j ∈ range m, f (2*(j:ℝ)/(n*(n-1:ℝ)))

theorem grid_sum (g : ℕ → ℝ) (k l : ℕ) :
    ∑ j ∈ range (k*l), g j = ∑ i ∈ range k, ∑ r ∈ range l, g (i*l+r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem sum_index (n : ℕ) : (∑ i ∈ range n, (i:ℝ)) = n*(n-1:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem sum_square (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)^2) = n*(n-1:ℝ)*(2*n-1:ℝ)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem log_lipschitz {x y : ℝ} (hx : x ≤ 3/4) (hy : y ≤ 3/4) :
    |f x - f y| ≤ 4 * |x-y| := by
  have h₁ (u v : ℝ) (hu : u ≤ 3/4) (hv : v ≤ 3/4) : f u - f v ≤ 4*|u-v| := by
    have h := tangent v u (by linarith) (by linarith)
    have he : (u-v)/(1-u) ≤ 4*|u-v| := by
      rw [div_le_iff₀ (by linarith : 0 < 1-u)]
      nlinarith [le_abs_self (u-v),abs_nonneg (u-v)]
    unfold f
    rw [←neg_sub u v, neg_div] at h
    linarith
  rw [abs_le]
  have h₂ := h₁ y x hy hx
  rw [abs_sub_comm y x] at h₂
  exact ⟨by linarith,h₁ x y hx hy⟩

theorem tangent_error {x y : ℝ} (hx : x ≤ 3/4) (hy : y ≤ 3/4) :
    |f x - f y - (x-y)/(1-y)| ≤ 16*(x-y)^2 := by
  have h₁ := tangent x y (by linarith) (by linarith)
  have h₂ := tangent y x (by linarith) (by linarith)
  have hd : 0 < 1-x := by linarith
  have he : 0 < 1-y := by linarith
  have hr : -(y-x)/(1-x) - (x-y)/(1-y) = (x-y)^2 / ((1-x)*(1-y)) := by
    field_simp
    ring
  have hb : (x-y)^2 / ((1-x)*(1-y)) ≤ 16*(x-y)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ 16 * ((1-x)*(1-y)) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left this (sq_nonneg (x-y))]
  unfold f
  rw [neg_div] at hr
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem step_bound {u h r b : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hb : h ≤ b) (hr : u+h ≤ r) (ht : r ≤ 3/4) :
    |f (u+h) - f u - h*(1+u)| ≤ h*(b+4*r^2) := by
  have he : 0 < 1-u := by linarith
  have hd : 0 < 1-(u+h) := by linarith
  have h₁ := tangent (u+h) u (by linarith) (by linarith)
  have h₂ := tangent u (u+h) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at h₁
  rw [show u-(u+h) = -h by ring, neg_div] at h₂
  have h₃ : h*(1+u) ≤ h/(1-u) := by
    rw [le_div_iff₀ he]
    nlinarith only [mul_nonneg hh (sq_nonneg u)]
  have h₄ : 1/(1-(u+h)) ≤ 1+u+(b+4*r^2) := by
    have hx : (u+h)^2 / (1-(u+h)) ≤ 4*r^2 := by
      rw [div_le_iff₀ hd]
      have hsq : (u+h)^2 ≤ r^2 := by gcongr
      nlinarith [sq_nonneg r]
    have hp : 1/(1-(u+h)) = 1+(u+h)+(u+h)^2/(1-(u+h)) := by
      field_simp
      ring
    linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ hh
  rw [←mul_div_assoc, mul_one] at h₅
  unfold f
  rw [abs_of_nonneg (by linarith)]
  linarith

variable {n d m : ℕ}

theorem shape (hd : 2 ≤ d) (hs : 2*d ≤ n) :
    0 < (n:ℝ) ∧ 0 < (n:ℝ)-1 ∧ 0 < rho n d ∧ rho n d ≤ 3/4 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (2:ℝ)*d ≤ n := by exact_mod_cast hs
  have hn : 0 < (n:ℝ)-1 := by linarith
  unfold rho
  refine ⟨by linarith,hn,by positivity,?_⟩
  rw [div_le_iff₀ hn]
  linarith

private theorem grid_change (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    (∑ j ∈ range m, -Real.log (1-(2*(j:ℝ)+1)/(n*(n-1:ℝ)))) -
        n * (∑ i ∈ range d, -Real.log (1-(i:ℝ)/(n-1:ℝ))) + left n m =
      ∑ i ∈ range d, ∑ r ∈ range n,
        (f ((i:ℝ)/(n-1:ℝ) + r/(n*(n-1:ℝ))) - f ((i:ℝ)/(n-1:ℝ))) := by
  obtain ⟨hn,hn',_,_⟩ := shape hd hs
  let g (j : ℕ) := f (j/(n*(n-1:ℝ)))
  have ha := grid_sum g m 2
  simp only [sum_range_succ, sum_range_zero,Nat.add_zero,zero_add] at ha
  have hb := grid_sum g d n
  rw [Nat.mul_comm m 2,←he,Nat.mul_comm n d] at ha
  have hc := ha.symm.trans hb
  simp only [g,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    mul_comm _ (2:ℝ), sum_add_distrib] at hc
  have h₁ (i r : ℕ) :
      ((i:ℝ)*n+r)/(n*(n-1:ℝ)) = (i:ℝ)/(n-1:ℝ) + r/(n*(n-1:ℝ)) := by field_simp
  simp only [h₁] at hc
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  unfold left f at *
  linarith

private theorem grid_drift (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := rho n d
    |(∑ j ∈ range m, -Real.log (1-(2*(j:ℝ)+1)/(n*(n-1:ℝ)))) -
        n * (∑ i ∈ range d, -Real.log (1-(i:ℝ)/(n-1:ℝ))) + left n m -
        (d/2 + (d-1:ℝ)*ρ/4)| ≤ ρ/2 + 2*d*ρ^2 := by
  obtain ⟨hn,hn',hp,hr⟩ := shape hd hs
  let u (i : ℕ) := (i:ℝ)/(n-1:ℝ)
  let h (r : ℕ) := r/(n*(n-1:ℝ))
  let c := 1/(n-1:ℝ)+4*rho n d^2
  have h₁ (r : ℕ) (h₀ : r ∈ range n) : h r ≤ 1/(n-1:ℝ) := by
    have h₁ : (r:ℝ) ≤ n := Nat.cast_le.mpr (mem_range.mp h₀).le
    unfold h
    field_simp
    exact h₁
  have hb (i : ℕ) (hi : i ∈ range d) (r : ℕ) (hr' : r ∈ range n) :
      |f (u i + h r) - f (u i) - h r * (1 + u i)| ≤ h r * c := by
    apply step_bound (by unfold u; positivity) (by unfold h; positivity) (h₁ r hr') _ hr
    apply (add_le_add le_rfl (h₁ r hr')).trans
    unfold u rho
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast mem_range.mp hi) hn'.le
  have hu : (∑ i ∈ range d, u i) = (d-1:ℝ)*rho n d/2 := by
    unfold u rho
    simp only [div_eq_mul_inv,←sum_mul,sum_index]
    ring
  have hh : (∑ r ∈ range n, h r) = 1/2 := by
    unfold h
    simp only [div_eq_mul_inv,←sum_mul,sum_index]
    field_simp
  have h₂ : (∑ i ∈ range d, ∑ r ∈ range n, h r * (1 + u i)) =
      (d:ℝ)/2+(d-1:ℝ)*rho n d/4 := by
    simp only [←sum_mul,hh,←mul_sum,sum_add_distrib,hu,sum_const,card_range,nsmul_eq_mul]
    ring
  have h₃ : (∑ _i ∈ range d, ∑ r ∈ range n, h r * c) =
      rho n d/2 + 2*d*rho n d^2 := by
    simp only [←sum_mul,hh,sum_const,card_range,nsmul_eq_mul]
    unfold c rho
    ring
  dsimp only
  rw [grid_change hd hs he,←h₂,←h₃,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hb i hi))

private theorem shift (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    -(n * rho n d)/2 ≤ m * Real.log (1-1/(n:ℝ)) ∧
    m * Real.log (1-1/(n:ℝ)) ≤ -(d:ℝ)/2 := by
  obtain ⟨hn,hn',_,_⟩ := shape hd hs
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hp : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hn).mpr (by linarith))
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hk := Real.log_le_sub_one_of_pos hp
  constructor
  · have hl' : -1/(n-1:ℝ) ≤ Real.log (1-1/(n:ℝ)) := by
      rw [show (1-1/(n:ℝ))⁻¹ = n/(n-1:ℝ) by field_simp] at hl
      have hr : n/(n-1:ℝ)-1 = 1/(n-1:ℝ) := by field_simp; ring
      rw [hr] at hl
      rw [neg_div]
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg m))
    unfold rho
    field_simp
    linarith
  · have hk' : Real.log (1-1/(n:ℝ)) ≤ -1/(n:ℝ) := by rw [neg_div]; linarith
    apply le_trans (mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg m))
    field_simp
    linarith

theorem scale_error (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := rho n d
    |Real.log (regularScale n d m) + left n m - 1/4 - d*ρ/4| ≤ 2*ρ+2*d*ρ^2 := by
  obtain ⟨hn,hn',hp,hr⟩ := shape hd hs
  have h₁ := grid_drift hd hs he
  obtain ⟨h₂,h₃⟩ := shift hd hs he
  have h₄ : (n:ℝ)*rho n d = d+rho n d := by unfold rho; field_simp; ring
  dsimp only at *
  rw [(gridScale n d m (by omega) hs he).2,abs_le]
  rw [abs_le] at h₁
  constructor <;> linarith

end Grid
end EdgeOrders
