module

public import HighConnectivity.Process

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HighConnectivity

variable {V : Type}

/-- Charge a saturated vertex with at least two internal neighbors to internal edges. See `lem:internal`. -/
theorem internal (r j h : ℕ) (hr : r ≤ j) (hi : 3*r ≤ 2*j+h) :
    6*r ≤ 5*j + min j (2*h) := by
  omega

/-- Identify the exceptional prefix when the outside neighborhood is small. See `lem:contacts`. -/
theorem contacts (d r j h : ℕ) (hd : 3 ≤ d) (hh : h < d)
    (hi : d*r ≤ h+2*j) (he : d*r ≤ h+j+r*(r-1)/2) :
    6*r ≤ 5*j ∨ (r = 1 ∧ j = 1 ∧ h+1 = d) := by
  by_cases h1 : r = 1
  · subst r
    simp at he
    omega
  by_cases h2 : r = 2
  · subst r
    norm_num at he
    omega
  by_cases h3 : r = 3
  · subst r
    omega
  by_cases h4 : 4 ≤ r
  · have h5 : d + 3*r ≤ d*r + 3 := by
      nlinarith
    omega
  omega

/-- The small-set bound vanishes even with the loss from an exceptional prefix. See `lem:exponent`. -/
theorem exponent (d k : ℕ) (hd : 3 ≤ d) (hk : 2 ≤ k) (x : ℕ → ℝ)
    (hx : Filter.Tendsto x Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => x n ^ d / x n ^ ((d-1)*k)) Filter.atTop (nhds 0) := by
  let e := (d-1)*k - d
  have h1 : d < (d-1)*k := by
    have h := Nat.mul_le_mul_left (d-1) hk
    omega
  have he : 0 < e := Nat.sub_pos_of_lt h1
  have heq : (d-1)*k = d+e := (Nat.add_sub_of_le h1.le).symm
  have ht := hx.inv_tendsto_atTop.pow e
  rw [zero_pow he.ne'] at ht
  apply ht.congr'
  filter_upwards [hx.eventually (Filter.eventually_gt_atTop 0)] with n hn
  change (x n)⁻¹ ^ e = _
  rw [heq, pow_add, inv_pow]
  field_simp

end HighConnectivity
