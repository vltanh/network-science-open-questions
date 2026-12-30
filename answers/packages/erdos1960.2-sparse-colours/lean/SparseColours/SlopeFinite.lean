module

public import SparseColours.SlopeInside
public import SparseColours.SlopeJoint

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n m M k q : ℕ} {θ : ℝ}

variable (q : ℕ) [NeZero q]

lemma cost_finite (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hk : (m:ℝ)*((1-θ)/2) ≤ k+1) (hm : m ≤ M) (hM : q ≤ M) :
    (q:ℝ) * ordinary q (n+n) m ≤
      q * (2 * (ordinary q n k + 1 + sqrt n + m / sqrt n) + m/n) +
      m*θ * (endpointBound q n M)^2 := by
  have hθ₁ : θ ≤ 1 := by linarith
  have hc := value_compare q hn hθ hθ' m (start n)
  rw [whole_start] at hc
  have hp := mix_le hθ hθ₁ (shift_peel q) m (start n)
  rw [mix_mul,mix_add,mix_mul,mix_add,thin_x hn,thin_y hn] at hp
  have hi := ordinary_thin q hn (by linarith) (by linarith) hk
  change (q:ℝ) * mix θ (fun w => value q (whole w)) m (start n) ≤
    q * (thin _ (ordinary q n) m + thin _ (ordinary q n) m) + _ at hp
  have hh := survivors_estimate hn hθ hθ₁ hm hM
  have hq := Nat.cast_nonneg (α:=ℝ) q
  unfold ordinary
  unfold ordinary at hi hp
  linarith only [mul_le_mul_of_nonneg_left hc hq,hp,mul_le_mul_of_nonneg_left hi hq,hh]

lemma budget_finite (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hk : (m:ℝ)*((1-θ)/2) ≤ k+1) (hm : m ≤ M) (hM : q ≤ M) (r w : ℕ) :
    (q:ℝ) * (w/(n+n:ℝ) * (1 - iidGood q (n+n) w m)) ≤
      q * (r/(n:ℝ) + k/(n:ℝ) * (1 - iidGood q n r k) + 1/n +
        (1 + 2*(m/(n+n:ℝ))) / sqrt n + (m/(n+n:ℝ))/n) +
      m/(n+n:ℝ)*θ * (endpointBound q n M)^2 := by
  have hq := Nat.cast_nonneg (α:=ℝ) q
  have hl := ordinary_low q (show 2 ≤ n+n by omega) m w
  have hu := ordinary_high q hn k r
  have hc := cost_finite q hn hθ hθ' hk hm hM
  have he : (q:ℝ) * ((w:ℝ) * (1 - iidGood q (n+n) w m)) ≤
      q * (2 * (r + (k:ℝ)*(1-iidGood q n r k) + 1 + sqrt n + m / sqrt n) + m/n) +
      m*θ * (endpointBound q n M)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hl hq, mul_le_mul_of_nonneg_left hu hq,hc]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+n by positivity)
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · field_simp
  · field_simp
    linear_combination (q:ℝ) * 2 * n * (Real.sq_sqrt (Nat.cast_nonneg n))

end SparseColours.Occ.Slope
