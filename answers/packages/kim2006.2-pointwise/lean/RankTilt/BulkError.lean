module

public import RankTilt.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem leading_order {n d m : ℝ} (hn : 0 < n) (hd : 2 ≤ d) (hm : d ≤ m)
    (he : n*d = 2*m) :
    d^2/(12*n) ≤ (d-1)^3/m*(1-1/m^2)/24 + d/n := by
  have h₀ : 0 < m := by linarith
  have h₁ : d^2/(12*n) = d^3/(24*m) := by
    field_simp
    linarith
  have h₂ : d/n = d^2/(2*m) := by
    field_simp
    nlinarith
  have h₃ : (d-1)^3/m^2 ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ d^3 := by gcongr <;> linarith
      _ = d * d^2 := by ring
      _ ≤ _ := by gcongr
  rw [h₁,h₂]
  have h₄ : d^3 ≤ (d-1)^3 - (d-1)^3/m^2 + 12*d^2 := by nlinarith
  linear_combination h₄ / (24*m)

private theorem noise_upper (m ℓ : ℕ) (hm : 0 < m) (hl : 1 ≤ ℓ) :
    let u := (ℓ:ℝ)^2/m
    (↑(2*ℓ:ℕ) : ℝ)*pairNoise m (2*ℓ) ((ℓ:ℝ)/m) ≤ 4*u+8*ℓ*u^2 := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hℓ : (1:ℝ) ≤ ℓ := Nat.one_le_cast.mpr hl
  unfold pairNoise
  push_cast
  field_simp
  nlinarith

private theorem variance_upper (m ℓ : ℕ) (hm : 0 < m) (hl : 1 ≤ ℓ) {x d : ℝ}
    (hx : x ≤ 1/2) (hd : (ℓ:ℝ) ≤ d) (hu : (ℓ:ℝ)^2/m ≤ 2*x) :
    (ℓ:ℝ)^2/m * (m*pairVariance m (2*ℓ) ((ℓ:ℝ)/m)) ≤
      8*(d*x^2)*(5+32*(d*x^2)) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₁ := noise_upper m ℓ hm hl
  have hx' : 0 ≤ x := by nlinarith [show 0 ≤ (ℓ:ℝ)^2/m by positivity]
  have hd' : 0 ≤ d := (Nat.cast_nonneg _).trans hd
  have h₂ : ℓ*((ℓ:ℝ)^2/m)^2 ≤ 4*(d*x^2) := by
    rw [show 4*(d*x^2) = d*(2*x)^2 by ring]
    gcongr
  have h₃ : (↑(2*ℓ:ℕ) : ℝ)*pairNoise m (2*ℓ) ((ℓ:ℝ)/m) ≤ 4+32*(d*x^2) := by
    dsimp only at h₁
    linarith
  calc
    _ = 2 * (ℓ*((ℓ:ℝ)^2/m)^2) *
        (1+(↑(2*ℓ:ℕ) : ℝ)*pairNoise m (2*ℓ) ((ℓ:ℝ)/m)) := by
      unfold pairVariance
      push_cast
      field_simp
    _ ≤ 8*(d*x^2)*(5+32*(d*x^2)) := by
      have hn : 0 ≤ pairNoise m (2*ℓ) ((ℓ:ℝ)/m) := by unfold pairNoise; positivity
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by nlinarith)

private theorem finite_loss {x d u H Y r : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hu : u ≤ 2*x)
    (hh : 0 ≤ H) (hy : u*Y ≤ 8*(d*x^2)*(5+32*(d*x^2))) (hr : 0 ≤ r) (hr' : r ≤ 2*x) :
    x + u * (16 + 44 * (10000000000000 * (3 * Y + H^2))) +
        200*r*(1+H)+10*d*r^2 ≤
      1000000000000000000 * (x*(1+H^2)+(d*x^2)*(1+d*x^2)) := by
  have h₁ : r*(1+H) ≤ 2*x*(2+H^2) := by
    apply mul_le_mul hr' _ (by positivity) (by positivity)
    nlinarith
  have h₂ : d*r^2 ≤ d*(2*x)^2 := by gcongr
  have h₃ := mul_le_mul_of_nonneg_right hu (sq_nonneg H)
  have h₄ : 0 ≤ x * H^2 := by positivity
  have h₅ : 0 ≤ d*x^2 := by positivity
  have h₆ : 0 ≤ (d*x^2)^2 := by positivity
  linarith only [hy,hu,h₁,h₂,h₃,h₄,h₅,h₆,hx]

/-- The pair exponent cancels the deterministic deficit up to the explicit bulk error. -/
theorem pairCorrectionBound (n d m : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := (d:ℝ)/(n-1:ℝ)
    (d:ℝ)^2/(12*n) + 200*ρ*(1+harmonicTail m 0) + 10*d*ρ^2 ≤
      pairCorrection m (d-1) + bulkError n d m := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (2:ℝ)*d ≤ n := by exact_mod_cast hs
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hn : 0 < (n:ℝ) := by linarith
  have hr : 0 < (n-1:ℝ) := by linarith
  have hm' : (d:ℝ) ≤ m := by nlinarith
  have hm : 0 < (m:ℝ) := by linarith
  have hℓ : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hu : ((d-1:ℕ):ℝ)^2/m ≤ 2*((d:ℝ)/n) := by
    rw [hℓ]
    have hh : (d:ℝ)^2/m = 2*((d:ℝ)/n) := by field_simp; nlinarith
    rw [←hh]
    gcongr <;> linarith
  have hx : (d:ℝ)/n ≤ 1/2 := by field_simp; linarith
  have hρ : (d:ℝ)/(n-1:ℝ) ≤ 2*((d:ℝ)/n) := by field_simp; linarith
  have hy := variance_upper m (d-1) (Nat.cast_pos.mp hm) (by omega)
    hx (show ((d-1:ℕ):ℝ) ≤ d by linarith) hu
  have hT : 0 ≤ harmonicTail m 0 := sum_nonneg (fun _ _ => by positivity)
  have hw := finite_loss (by positivity) (Nat.cast_nonneg d) hu hT hy (by positivity) hρ
  have hz := leading_order hn hd' hm' he'
  rw [←hℓ] at hz
  rw [show (d:ℝ)*((d:ℝ)/n)^2 = (d:ℝ)^3/(n:ℝ)^2 by ring] at hw
  unfold pairCorrection pairBudget bulkError
  dsimp only
  linarith only [hz,hw]

end RankTilt
