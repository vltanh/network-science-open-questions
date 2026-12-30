module

public import SparseColours.DeviationDefs
public import SparseColours.Bipartite
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

/-- The reciprocal of the exponential scale per unit of cost. -/
def gain (q n u : ℕ) : ℝ := 1 / ((4*(q:ℝ))^q * earlyRate q n u)

/-- Inverse of the multiplier for an internal edge on k vertices. -/
def stepSize (n k : ℕ) : ℝ := k / (8*(n:ℝ))

/-- Weight for a candidate set before its internal edges are inspected. -/
def price (n u k : ℕ) : ℝ := u * exp ((k:ℝ)/16) * stepSize n k ^ k

def slack (q : ℕ) : ℕ := if q = 3 then 1 else 0

lemma rate_ge (q n u : ℕ) : ((u:ℝ)/n)^q ≤ earlyRate q n u := by
  unfold earlyRate
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma rate_pos (q : ℕ) (hn : 0 < n) (hu : 0 < u) : 0 < earlyRate q n u :=
  lt_of_lt_of_le (by positivity) (rate_ge _ _ _)

lemma step_pos (hn : 0 < n) (hk : 0 < k) : 0 < stepSize n k := by
  unfold stepSize; positivity

lemma step_le (hn : 0 < n) (hk : k ≤ n) : stepSize n k ≤ 1 := by
  unfold stepSize
  rw [div_le_iff₀ (by positivity : 0 < (8:ℝ)*n)]
  have h : (k:ℝ) ≤ n := by exact_mod_cast hk
  linarith only [h,Nat.cast_nonneg (α:=ℝ) n]

lemma price_nn (n u k : ℕ) : 0 ≤ price n u k := by unfold price stepSize; positivity

lemma gain_pos (hq : 3 ≤ q) (hn : 0 < n) (hu : 0 < u) : 0 < gain q n u := by
  have := rate_pos q hn hu
  unfold gain; positivity

private lemma power_exp {b j : ℕ} (hj : j ≤ b) (k : ℕ) :
    ((k:ℝ)/(32*b))^j ≤ exp ((k:ℝ)/32) := by
  have h : (j.factorial:ℝ) ≤ (b:ℝ)^j := by
    exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj j)
  rw [show (k:ℝ)/(32*b) = k/32/b by ring,div_pow]
  exact (div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast Nat.factorial_pos j) h).trans
    (Real.pow_div_factorial_le_exp _ (by positivity) _)

private lemma smooth_step (hq : 3 ≤ q) (hn : 0 < n) (hu : 0 < u) (k : ℕ) :
    gain q n u * stepSize n k ^ q ≤ ((k:ℝ)/(32*((q*u:ℕ):ℝ)))^q := by
  have hq' : 0 < (q:ℝ) := by positivity
  have he := one_div_le_one_div_of_le (by positivity : 0 < (4*(q:ℝ))^q * ((u:ℝ)/n)^q)
    (mul_le_mul_of_nonneg_left (rate_ge q n u) (by positivity))
  refine (mul_le_mul_of_nonneg_right he (show 0 ≤ stepSize n k ^ q by
    unfold stepSize; positivity)).trans_eq ?_
  unfold stepSize
  rw [← mul_pow,one_div,← inv_pow,← mul_pow,Nat.cast_mul]
  congr 1
  field_simp
  ring

private lemma first_step (hq : 3 ≤ q) (hn : 0 < n) (hu : 0 < u) (k : ℕ) :
    gain q n u * stepSize n k ^ (q-slack q) ≤ u * exp ((k:ℝ)/32) := by
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  by_cases h : q = 3
  · subst q
    have h₀ : 1 / ((n:ℝ)^2*u) ≤ earlyRate 3 n u := by
      simp only [earlyRate,ite_true]
      exact le_max_right _ _
    have h₁ := one_div_le_one_div_of_le
      (by positivity : 0 < (4*((3:ℕ):ℝ))^3 * (1/((n:ℝ)^2*u)))
      (mul_le_mul_of_nonneg_left h₀ (by positivity))
    have h₂ : 0 ≤ stepSize n k ^ (3 - slack 3) := by unfold stepSize; positivity
    refine (mul_le_mul_of_nonneg_right h₁ h₂).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (power_exp (b:=3) (j:=2) (by decide) k)
        (Nat.cast_nonneg _)))
    rw [show 3 - slack 3 = 2 by rfl,stepSize]
    push_cast
    field_simp
    nlinarith only [sq_nonneg (k:ℝ)]
  have hs : slack q = 0 := ite_eq_right h
  rw [hs,Nat.sub_zero]
  have hqu := Nat.le_mul_of_pos_right q hu
  exact ((smooth_step hq hn hu k).trans (power_exp hqu k)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hu')


/-- A set paying for d monochromatic edges has enough internal edges
to absorb d powers of the gain. -/
lemma charge_set {e : ℕ} (hq : 3 ≤ q) (hn : 0 < n) (hu : 0 < u)
    (hk : 0 < k) (hkn : k ≤ n) (hd : 0 < d) (hd' : d ≤ u)
    (he : k + q*d ≤ e + slack q) :
    gain q n u ^ d ≤ price n u k * (stepSize n k)⁻¹ ^ e := by
  have hg := gain_pos hq hn hu
  have hw := step_pos hn hk
  have h₀ := step_le hn hkn
  have h₁ := first_step hq hn hu k
  have h₂ : (gain q n u * stepSize n k ^ q)^(d-1) ≤ exp ((k:ℝ)/32) := by
    refine (pow_le_pow_left₀ (by positivity) (smooth_step hq hn hu k) (d-1)).trans ?_
    rw [← pow_mul]
    exact power_exp (Nat.mul_le_mul_left _ (by omega)) _
  have hsq : slack q ≤ q := by unfold slack; split <;> omega
  have hx : q-slack q + q*(d-1) + k ≤ e := by
    rw [Nat.mul_sub, Nat.mul_one]; have := Nat.le_mul_of_pos_right q hd
    omega
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [mul_pow,mul_mul_mul_comm,← pow_mul,← pow_add, ← pow_succ',Nat.sub_add_cancel hd,
    mul_assoc (u:ℝ),← Real.exp_add,show (k:ℝ)/32+k/32=k/16 by ring] at h₃
  rw [price, inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ gain q n u ^ d * stepSize n k ^ (q-slack q + q*(d-1) + k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le h₀ hx) (by positivity)
    _ ≤ _ := by
      rw [pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)


end SparseColours.Deviation
