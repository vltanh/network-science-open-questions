module

public import MayerRatios.DiffCentralStep

@[expose] public section

namespace MayerRatios.Difference.Central

noncomputable section

variable {t h : ℝ} {k m n : ℕ}

lemma lower (ht : 1 ≤ t) (hu : h ≤ 1/524288) (hc : central t h n (k,m)) :
    (n:ℝ)/65536 ≤ (n:ℝ)-k := by
  have ht₀ := zero_le_one.trans ht
  obtain ⟨hm,hd⟩ := hc
  have he := (abs_le.mp hd).2
  simp only [drift] at he
  change 1/16384 * (n:ℝ) ≤ (m:ℝ) at hm
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left hm ht₀,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ (1+t)*n by positivity),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)]

def cost (i : ℕ) : ℝ := 8*65537 + 1 + 65538*(i:ℝ)

def budget (i : ℕ) := 65536 * cost i

lemma budget_pos (i : ℕ) : 0 < budget i := by
  unfold budget cost
  positivity

lemma scale_up {x : ℝ} (hx : 0 ≤ x) (hl : (n:ℝ)/65536 ≤ (n:ℝ)-k) (i : ℕ) :
    cost i * (x*n) ≤ ((n:ℝ)-k+i+1) * (budget i * x) := by
  have hn : (n:ℝ) ≤ 65536 * ((n:ℝ)-k+i+1) := by
    linarith only [hl,Nat.cast_nonneg (α := ℝ) i]
  have hcost : 0 ≤ cost i := by unfold cost; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hx) hcost).trans_eq ?_
  unfold budget
  ring

lemma first_bound (ht : 1 ≤ t) (ht' : t ≤ 65536) (hh : 0 < h) (hu : h ≤ 1/524288)
    (hn : 1 ≤ h^2*n) (hc : central t h n (k,m)) (i : ℕ) :
    |drift t k m n - 1 - (2+t)*i| ≤ ((n:ℝ)-k+i+1) * (budget i * h) := by
  have ha : 1 ≤ h*n := hn.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [hh,hu] : h^2 ≤ h) (Nat.cast_nonneg n))
  have hd : |drift t k m n| ≤ 8*(1+t)*h*n := hc.2
  have ht₀ := zero_le_one.trans ht
  refine le_trans ?_ (scale_up hh.le (lower ht hu hc) i)
  calc
    _ ≤ |drift t k m n| + |(1:ℝ)| + |(2+t)*i| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ 8*65537*(h*n) + 1 + 65538*(i:ℝ) := by
      rw [abs_one,abs_of_nonneg (by positivity : 0 ≤ (2+t)*i)]
      linarith only [hd,mul_le_mul_of_nonneg_right ht' (show 0 ≤ h*n by positivity),
        mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) i)]
    _ ≤ _ := by
      unfold cost
      linarith only [ha,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) i)]

lemma second_bound (ht : 1 ≤ t) (ht' : t ≤ 65536) (hu : h ≤ 1/524288)
    (hn : 1 ≤ h^2*n) (hc : central t h n (k,m)) (i : ℕ) :
    |(1+t)*i| ≤ ((n:ℝ)-k+i+1) * (budget i * h^2) := by
  have ht₀ := zero_le_one.trans ht
  refine le_trans ?_ (scale_up (sq_nonneg h) (lower ht hu hc) i)
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+t)*i)]
  unfold cost
  have hi := Nat.cast_nonneg (α := ℝ) i
  linarith only [hi,hn,mul_le_mul_of_nonneg_left hn hi,mul_le_mul_of_nonneg_right ht' hi]

lemma propagate (ht : 1 ≤ t) (ht' : t ≤ 65536) (hh : 0 < h) (hu : h ≤ 1/524288)
    (hn : 1 ≤ h^2*n) (hc : central t h n (k,m)) (i : ℕ) :
    |difference (i+1) (weight t k m) n| ≤ budget i * h * |difference i (weight t k m) n| +
      budget i * h^2 * |difference (i-1) (weight t k m) n| := by
  have hd : 0 < (n:ℝ)-k+i+1 := by
    linarith only [lower ht hu hc,Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) i]
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd,← abs_mul,recurrence,abs_of_pos hd,mul_add,
    ← mul_assoc _ (budget i * h),← mul_assoc _ (budget i * h^2)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (first_bound ht ht' hh hu hn hc i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (second_bound ht ht' hu hn hc i) (abs_nonneg _))

end
end MayerRatios.Difference.Central
