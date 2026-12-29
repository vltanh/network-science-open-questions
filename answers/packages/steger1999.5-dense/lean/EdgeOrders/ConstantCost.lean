module

public import EdgeOrders.Factorial

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

open Filter Topology

namespace Growing

def densityCost (x y : ℝ) : ℝ := 4*x*y + 51*x + 2*y + 10*Real.sqrt (2*y)
def sizeCost (d k : ℝ) : ℝ := 4000/k + 2/d + 4*(1+Real.log k)/k

variable {n d m q k : ℕ}

private theorem base_cost (hd : 1 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m) (hp : n ≤ d^2) :
    cliqueLoss n d m q + 5 ≤ 2000*d + 4*(q:ℝ)^2/m + 2*q*((d:ℝ)/n) := by
  let ρ := (d:ℝ)/(n-1:ℝ)
  have hd' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hh' : 2*(d:ℝ) ≤ n := by exact_mod_cast hh
  have hn : 0 < (n:ℝ) := by linarith
  have hm : 0 < (m:ℝ) := by
    have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
    nlinarith
  have h₁ : (d:ℝ)^2/(12*n) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hρ : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have hρ' : ρ ≤ 1 := (div_le_one (by linarith : 0 < (n:ℝ)-1)).mpr (by linarith)
  have hm' : (m:ℝ) ≤ (d:ℝ)^3 := by
    exact_mod_cast (show m ≤ d^3 by nlinarith [Nat.mul_le_mul_right d hp])
  have h₂ : Real.log m ≤ 3*d := by
    have h := Real.log_le_log hm hm'
    rw [Real.log_pow,Nat.cast_ofNat] at h
    linarith [Real.log_le_sub_one_of_pos (show 0 < (d:ℝ) by linarith)]
  have h₃ : ρ * (2+Real.log m) ≤ 5*d := by
    nlinarith
  have h₄ : 10*d*ρ^2 ≤ 10*d := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hρ hρ')
  unfold cliqueLoss
  unfold ρ at *
  linarith only [h₁,h₃,h₄,hd']

private theorem cost_terms (n d m q k : ℝ) (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (hq : 0 < q) (hk : 0 < k) (he : n*d = 2*m) (hs : d*k = 2*q) :
    2000*d + 4*q^2/m + 2*q*(d/n) + 10*Real.sqrt (q*k^2) +
      98*q^4/(m*(q*k^2)) + (k+k^2) = q*(4000/k+2/d+densityCost (d/n) (k/d)) := by
  have h₁ : 4*q^2/m = q*(4*(d/n)*(k/d)) := by
    field_simp
    nlinarith [congrArg (fun x => x*n) hs, congrArg (fun x => x*k) he]
  have h₂ : 98*q^4/(m*(q*k^2)) = q*(49*(d/n)) := by
    field_simp
    nlinarith [congrArg (fun x => x*n) (congrArg (fun x => x^2) hs),
      congrArg (fun x => x*d*k^2) he]
  have h₃ : Real.sqrt (q*k^2) = q*Real.sqrt (2*(k/d)) := by
    have ht : q*k^2 = q^2*(2*(k/d)) := by
      field_simp
      linarith
    rw [ht,Real.sqrt_mul (by positivity),Real.sqrt_sq hq.le]
  have h₄ : k+k^2 = q*(2/d+2*(k/d)) := by
    rw [← show d*k/2 = q by linarith]
    field_simp
  have h₅ : 2000*d = q*(4000/k) := by field_simp; linarith
  rw [h₁,h₂,h₃,h₄,h₅,densityCost]
  ring

private theorem leading (hn : 0 < (n:ℝ)) (hd : 0 < (d:ℝ))
    (hm : 0 < (m:ℝ)) (hq : 0 < (q:ℝ)) (hk : 0 < (k:ℝ))
    (he : (n:ℝ)*d = 2*m) (hs : (d:ℝ)*k = 2*q) :
    q*(1+Real.log 4 - Real.log (k/((d:ℝ)^2/n)) - 4*(1+Real.log k)/k) ≤
      cliqueRate m q - 2*d*Real.log (k.factorial:ℝ) := by
  have h₁ := congrArg Real.log he
  have h₂ := congrArg Real.log hs
  rw [Real.log_mul hn.ne' hd.ne',Real.log_mul (by norm_num) hm.ne'] at h₁
  rw [Real.log_mul hd.ne' hk.ne',Real.log_mul (by norm_num) hq.ne'] at h₂
  have hf := (factorialWindow k (Nat.cast_pos.mp hk)).2
  have h₃ : 2*(d:ℝ)*Real.log (k.factorial:ℝ) ≤
      q*(4*Real.log k - 4 + 4*(1+Real.log k)/k) := by
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
    rw [← show (d:ℝ)*k/2=q by linarith]
    field_simp
    ring
  rw [cliqueRate,Real.log_div hk.ne' (by positivity),Real.log_div (by positivity) hn.ne',
    Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  linarith only [h₃,congrArg (fun x => (q:ℝ)*x) h₁,congrArg (fun x => (q:ℝ)*x) h₂]

theorem constant_bound (hd : 1 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m) (hp : n ≤ d^2)
    (hk : 1 ≤ k) (hs : d*k = 2*q) :
    let r := k/((d:ℝ)^2/n)
    let b := densityCost ((d:ℝ)/n) (k/(d:ℝ))
    q*(1+Real.log 4 - Real.log r - sizeCost d k - b) ≤ constantRate n d m q k := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 0 < (d:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hs' : (d:ℝ)*k = 2*q := by exact_mod_cast hs
  have hm : 0 < (m:ℝ) := by nlinarith
  have hq : 0 < (q:ℝ) := by nlinarith
  have h₁ := leading hn hd' hm hq hk' he' hs'
  have h₂ := cost_terms n d m q k hn hd' hm hq hk' he' hs'
  have h₃ := base_cost (q:=q) hd hh he hp
  dsimp only [sizeCost,constantRate,coarseLoss]
  linarith only [h₁,h₂,h₃]

theorem density_ceiling {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy' : y ≤ 1/8) :
    densityCost x y ≤ 40 := by
  have h : Real.sqrt (2*y) ≤ 1 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  unfold densityCost
  nlinarith

end Growing

end EdgeOrders
