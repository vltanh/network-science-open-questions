module

public import Pendant.Sharp
public import Pendant.WeightedCut

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Pendant

private lemma cut_bound (n s r : ℕ) (c t : ℝ) (hs : 1 ≤ s) (hsn : s < n)
    (hr : 2 ≤ r) (hrn : r < n) (ht : 1 ≤ t) (htn : t^2 ≤ (n:ℝ)-1)
    (hc : 0 ≤ c) (hv : validFactor n s r c) :
    c*t*(s+((r:ℝ)-1)*(n-2))*((n:ℝ)-2) ≤ s*(n-1)*(t+2)*r := by
  obtain ⟨H,hH,hex⟩ := attachmentTest n s r c t hs hsn hr hrn ht htn hv
  have hm : Fintype.card (Fin (n-1)) + 1 = n := by rw [Fintype.card_fin]; omega
  have hm' : (Fintype.card (Fin (n-1)):ℝ) = n-1 := by
    rw [Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  have h := weightedCut H (r-1) (by omega) _ (by positivity) hex
  dsimp only at h
  rw [hH, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one,hm'] at h
  have htp : 0 < t + 2 := by linarith only [ht]
  have hrp : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  field_simp at h
  linarith only [h]

lemma all_upper (n s r : ℕ) (hs : 1 ≤ s) (hsn : s < n) (hr : 2 ≤ r) (hrn : r < n)
    (c : ℝ) (hv : validFactor n s r c) :
    c ≤ (1+1/((n:ℝ)-2))^2*(1+2/Real.sqrt ((n:ℝ)-1))*
      ((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1))) := by
  have hn : (2:ℝ) < n := by exact_mod_cast (hr.trans_lt hrn)
  have hr' : (1:ℝ) < r := by exact_mod_cast show 1 < r by omega
  have hn₁ : (0:ℝ) < n-1 := by linarith only [hn]
  have hn₂ := sub_pos.mpr hn
  have hr₁ := sub_pos.mpr hr'
  have ht := Real.one_le_sqrt.mpr (by linarith only [hn] : (1:ℝ) ≤ n-1)
  rcases le_total c 0 with hc|hc
  · exact hc.trans (by positivity)
  let t := Real.sqrt ((n:ℝ)-1)
  have ht' : 0 < t := Real.sqrt_pos_of_pos hn₁
  have hu := cut_bound n s r c t hs hsn hr hrn ht (Real.sq_sqrt hn₁.le).le hc hv
  have h₀ := mul_le_mul_of_nonneg_right hu hn₁.le
  have h₁ : 0 ≤ c*t*((n:ℝ)-2)*s := by positivity
  rw [show (1:ℝ)+1/((n:ℝ)-2) = ((n:ℝ)-1)/((n:ℝ)-2) by field_simp; ring]
  change c ≤ _ * (1+2/t)*_
  field_simp
  linarith only [h₀,h₁]

end Pendant
