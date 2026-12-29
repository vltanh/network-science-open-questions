module

public import EdgeOrders.GridStep
public import EdgeOrders.Prefix

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Grid

def y (m t : ℕ) : ℝ := 1-(t:ℝ)/m

def v (m d : ℕ) (r : ℝ) : ℝ := ((d-1:ℝ)+(d-1:ℝ)^2*r)/(2*m)

def poly (n d : ℕ) (r : ℝ) : ℝ :=
  (1-2*r-(1-r)/d-2*rho n d*r^2)/n

variable {n d m t : ℕ}

theorem size_bounds (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    4 ≤ m ∧ d^2 ≤ m := by
  have h := Nat.mul_le_mul_right d hs
  constructor <;> nlinarith

theorem y_bounds (hm : 0 < m) (ht : t ∈ Ioc 0 m) : 0 ≤ y m t ∧ y m t ≤ 1 := by
  unfold y
  exact ⟨sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hm)).mpr
    (Nat.cast_le.mpr (mem_Ioc.mp ht).2)),sub_le_self _ (by positivity)⟩

theorem v_bounds (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : 0 ≤ v m d r ∧ v m d r ≤ rho n d := by
  have hn := (shape hd hs).2.1
  have hm : (4:ℝ) ≤ m := by exact_mod_cast (size_bounds hd hs he).1
  have hl : 0 < (d:ℝ)-1 := by
    have h : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  unfold v rho
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) hn]
  have hv := mul_le_of_le_one_right (sq_nonneg (d-1:ℝ)) hr'
  nlinarith [mul_le_mul_of_nonneg_right hv hn.le,congrArg (fun z : ℝ => z*d) he']

theorem ratio_cap (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : t ∈ Ioc 0 m) : 0 ≤ meanRatio m d t ∧ meanRatio m d t ≤ rho n d := by
  obtain ⟨hm,hs'⟩ := size_bounds hd hs he
  have hn := (shape hd hs).2.1
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  obtain ⟨h₁,h₂,_⟩ := ratioBounds m d t t (by omega) hm hs' (mem_Ioc.mp ht).1 le_rfl
    (mem_Ioc.mp ht).2
  refine ⟨h₁,h₂.trans ?_⟩
  unfold rho
  rw [div_le_div_iff₀ (by linarith : 0 < 2*(m-1:ℝ)) hn]
  have h₃ : (d-1:ℝ)*(n-1:ℝ) ≤ 2*(m-1:ℝ) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg d)]

private theorem envelope {m t a b : ℝ} (hm : 4 ≤ m) (ht : 1 ≤ t)
    (hu : t ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let z := (t-1)/(2*t-1) * (a/(m-1) + b*m/((m-1)*(m-2)))
    let u := (a+b)/(2*m)
    |z-u| ≤ 8*u/t := by
  have hp : 0 < m := by linarith
  have hp₁ : 0 < m-1 := by linarith
  have hp₂ : 0 < m-2 := by linarith
  have ht' : 0 < t := by linarith
  have ht₁ : 0 < 2*t-1 := by linarith
  have h₁ : (1-1/t)/2 ≤ (t-1)/(2*t-1) := by
    rw [le_div_iff₀ ht₁]
    field_simp
    nlinarith
  have h₂ : (t-1)/(2*t-1) ≤ 1/2 := by
    rw [div_le_iff₀ ht₁]
    linarith
  have h₃ : (a+b)/m ≤ a/(m-1) + b*m/((m-1)*(m-2)) := by
    rw [add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_left ha hp₁ (by linarith)
    · field_simp
      nlinarith [mul_nonneg hb (show 0 ≤ 3*m-2 by linarith)]
  have h₄ : a/(m-1)+b*m/((m-1)*(m-2)) ≤ (a+b)*m/((m-1)*(m-2)) := by
    field_simp
    linarith
  have h₅ : m^2 ≤ (1+8/t)*((m-1)*(m-2)) := by
    have h : (1+8/m)*((m-1)*(m-2)) ≤ (1+8/t)*((m-1)*(m-2)) := by gcongr
    apply le_trans _ h
    field_simp
    nlinarith
  have h₆ := mul_le_mul h₁ h₃ (by positivity) (by
    exact div_nonneg (by linarith) ht₁.le)
  have h₇ := mul_le_mul h₂ h₄ (by positivity) (by linarith)
  dsimp only
  rw [abs_le]
  constructor
  · have h := show 0 ≤ (a+b)/(m*t) by positivity
    linear_combination h₆ + 7/2*h
  · have h₈ : 1/2*((a+b)*m/((m-1)*(m-2))) ≤ (1+8/t)*((a+b)/(2*m)) := by
      have hh := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ a+b by positivity)
      field_simp at hh ⊢
      linarith
    linear_combination h₇ + h₈

theorem ratio_approx (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : t ∈ Ioc 0 m) : |meanRatio m d t - v m d (y m t)| ≤ 8*rho n d/t := by
  obtain ⟨hm,_⟩ := size_bounds hd hs he
  obtain ⟨hy,hy'⟩ := y_bounds (by omega : 0 < m) ht
  have hc := v_bounds hd hs he hy hy'
  have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have hu : (t:ℝ) ≤ m := Nat.cast_le.mpr (mem_Ioc.mp ht).2
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < (d:ℝ)-1 := by
    have h : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h₁ : meanRatio m d t = (t-1:ℝ)/(2*t-1:ℝ) *
      ((d-1:ℝ)/(m-1:ℝ) + (d-1:ℝ)^2*y m t*m/((m-1:ℝ)*(m-2:ℝ))) := by
    have h₂ : 0 < (m:ℝ)-1 := by linarith
    have h₃ : 0 < (m:ℝ)-2 := by linarith
    have h₄ : 0 < (2*t-1:ℝ) := by linarith
    unfold meanRatio deficitMean pairCount y
    field_simp
  rw [h₁]
  apply le_trans (envelope hm' ht' hu hl.le (show 0 ≤ (d-1:ℝ)^2*y m t by positivity))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 (by norm_num))
    (Nat.cast_nonneg _)

end Grid
end EdgeOrders
