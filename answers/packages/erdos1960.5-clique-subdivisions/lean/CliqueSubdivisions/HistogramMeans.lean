module

public import CliqueSubdivisions.HistogramCutoff
public import CliqueSubdivisions.HistogramTransfer

@[expose] public section

namespace CliqueSubdivisions.Histogram

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n s u : ℕ} {ζ η : ℝ}

lemma degree_nonneg (n : ℕ) (hζ : 0 < ζ) (i : ℕ) : 0 ≤ degreeRates n ζ i :=
  mul_nonneg (Nat.cast_nonneg _) (atom_nonneg hζ.le _)

lemma degree_summable (n : ℕ) (ζ : ℝ) : Summable (degreeRates n ζ) :=
  ((summable_nat_add_iff (f := poissonAtom ζ) 4).mpr (atom_sum ζ).summable).mul_left (n:ℝ)

private lemma shift_sum_nat {f : ℕ → ℝ} {v : ℝ} (h : HasSum f v) (r : ℕ) :
    HasSum (fun i => f (i+r)) (v - ∑ i ∈ range r, f i) :=
  (hasSum_nat_add_iff r).mpr (by rw [sub_add_cancel]; exact h)

lemma high_means (n : ℕ) (ζ : ℝ) :
    HasSum (fun i : ℕ => ((i:ℝ)+1)*degreeRates n ζ i)
      (n*poissonAtom ζ 2 - (meanSize n ζ - meanSurplus n ζ)) ∧
    HasSum (fun i : ℕ => ((i:ℝ)+2)*degreeRates n ζ i)
      (meanSurplus n ζ - n*poissonAtom ζ 3) := by
  have h (m : ℝ) := shift_sum_nat (((atom_first ζ).sub ((atom_sum ζ).mul_left m)).mul_left
    (n:ℝ)) 4
  constructor
  · convert h 3 using 1
    · funext i
      unfold degreeRates
      push_cast
      ring
    · norm_num [meanSize, meanSurplus, sum_range_succ, poissonAtom]
      ring
  · convert h 2 using 1
    · funext i
      unfold degreeRates
      push_cast
      ring
    · norm_num [meanSurplus, sum_range_succ, poissonAtom]
      ring

private lemma point_bound (n : ℕ) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (i : ℕ) :
    ((i:ℝ)+2) * degreeRates n ζ i ≤ 2*n*ζ^4*(1/2:ℝ)^i := by
  have he : degreeRates n ζ i ≤ n * ζ^4 * ζ^i := exact_bound n hζ ⟨i, Nat.lt_succ_self _⟩
  refine (mul_le_mul (linear_bound i) he (degree_nonneg _ hζ _) (by positivity)).trans ?_
  have h := pow_le_pow_left₀ (show 0 ≤ 2*ζ by positivity)
    (show 2*ζ ≤ 1/2 by linarith only [hζ']) i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_pow]
  ring

private lemma tail_le (n : ℕ) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    {f : ℕ → ℝ} {v : ℝ} (hs : HasSum f v)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ ((i:ℝ)+2) * degreeRates n ζ i) :
    |v - ∑ i ∈ range n, f i| ≤ 4*ζ^4 := by
  have ht := shift_sum_nat hs n
  rw [abs_of_nonneg (ht.nonneg (fun i => hf _))]
  have hg : HasSum (fun i : ℕ => (1/2 : ℝ)^i) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have hn : (n:ℝ) * (1/2:ℝ)^n ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have he := hg.mul_left (2*ζ^4)
  rw [show 2*ζ^4*2 = 4*ζ^4 by ring] at he
  apply hasSum_le _ ht he
  intro i
  refine ((hb _).trans (point_bound n hζ hζ' _)).trans ?_
  rw [pow_add]
  convert mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*ζ^4*(1/2:ℝ)^i by positivity) using 1 <;> ring

lemma omitted_rate (n : ℕ) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) :
    (∑' i, degreeRates n ζ i) - (∑ i ∈ range n, degreeRates n ζ i) ≤ 4*ζ^4 := by
  apply le_trans (le_abs_self _)
  apply tail_le n hζ hζ' (degree_summable n ζ).hasSum (degree_nonneg n hζ)
  intro i
  exact le_mul_of_one_le_left (degree_nonneg n hζ i) (by linarith [Nat.cast_nonneg (α:=ℝ) i])

lemma omitted_means (n : ℕ) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) :
    |n*poissonAtom ζ 2 - (meanSize n ζ - meanSurplus n ζ) -
      ∑ i : Fin n, ((i.val:ℝ)+1) * exactRates n n ζ i| ≤ 4*ζ^4 ∧
    |meanSurplus n ζ - n*poissonAtom ζ 3 -
      ∑ i : Fin n, ((i.val:ℝ)+2) * exactRates n n ζ i| ≤ 4*ζ^4 := by
  obtain ⟨h₁,h₂⟩ := high_means n ζ
  have hp := degree_nonneg n hζ
  constructor
  · have h := tail_le n hζ hζ' h₁ (fun i => mul_nonneg (by positivity) (hp i))
      (fun i => mul_le_mul_of_nonneg_right (by linarith) (hp i))
    rw [sum_range] at h
    exact h
  have h := tail_le n hζ hζ' h₂ (fun i => mul_nonneg (by positivity) (hp i)) (fun _ => le_rfl)
  rw [sum_range] at h
  exact h

def tolerance (n : ℕ) (η : ℝ) := 64 * max η (1/(n:ℝ))

lemma tolerance_nonneg (n : ℕ) (η : ℝ) : 0 ≤ tolerance n η :=
  mul_nonneg (by norm_num) (le_max_of_le_right (by positivity))

lemma fit_profile (hn : 0 < n) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (hp : nearProfile s u n ζ η) : histogramProfile s n u n ζ (tolerance n η) := by
  obtain ⟨_,_,hη,hs,hu⟩ := hp
  obtain ⟨ht₀,ht₁⟩ := omitted_means n hζ hζ'
  let m := max η (1/(n:ℝ))
  have hm : 0 ≤ m := hη.trans (le_max_left _ _)
  have hmn : 1 ≤ m*n :=
    (div_le_iff₀ (show 0 < (n:ℝ) by positivity)).mp (le_max_right _ _)
  have hmη : η*n ≤ m*n := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hζ₁ : ζ ≤ 1 := by linarith only [hζ']
  have h₃₂ : ζ^3 ≤ ζ^2 := pow_le_pow_of_le_one hζ.le hζ₁ (by omega)
  have h₄₃ : ζ^4 ≤ ζ^3 := pow_le_pow_of_le_one hζ.le hζ₁ (by omega)
  have h₄ : ζ^4 ≤ m*n*ζ^3 :=
    h₄₃.trans (le_mul_of_one_le_left (by positivity) hmn)
  have h₃ := mul_le_mul_of_nonneg_left h₃₂ (show 0 ≤ m*n by positivity)
  have h₂ : η*n*ζ^2 ≤ m*n*ζ^2 := mul_le_mul_of_nonneg_right hmη (by positivity)
  have h₁ : η*n*ζ^3 ≤ m*n*ζ^3 := mul_le_mul_of_nonneg_right hmη (by positivity)
  have he : 1/2 ≤ Real.exp (-ζ) := by linarith only [Real.add_one_le_exp (-ζ), hζ']
  have hp₂ : m*n*ζ^2/4 ≤ m*(n*poissonAtom ζ 2) := by
    norm_num [poissonAtom]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ m*n*ζ^2 by positivity)]
  have hp₃ : m*n*ζ^3/12 ≤ m*(n*poissonAtom ζ 3) := by
    norm_num [poissonAtom]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ m*n*ζ^3 by positivity)]
  rw [abs_le] at ht₀ ht₁ hs hu
  unfold histogramProfile tolerance
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,hu.1,hu.2,ht₀.1,ht₀.2,h₁,h₂,h₃,h₄,hp₂,
      show 0 ≤ m*n*ζ^2 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,ht₁.1,ht₁.2,h₁,h₄,hp₃,show 0 ≤ m*n*ζ^3 by positivity]

end

end CliqueSubdivisions.Histogram
