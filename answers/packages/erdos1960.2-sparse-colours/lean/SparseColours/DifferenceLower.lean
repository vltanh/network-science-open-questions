module

public import SparseColours.DifferenceStride
public import SparseColours.Centre

/-! Sharpness at every fixed order near the mean crossing time. -/

@[expose] public section
open Filter
open scoped Classical
noncomputable section

namespace SparseColours.Differences

open Occ
open Real (sqrt)

variable {n k Γ : ℕ} {C A ε μ : ℝ} {P : ℕ → ℝ}

private lemma small_tail (hn : 1 ≤ n) (hA : 0 < A) (hC : C ≤ A^2 * ε)
    {x p : ℝ} (hp : 0 ≤ p) (hx : A * sqrt n ≤ x) (h : x^2 * p ≤ C*n) : p ≤ ε := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show 0 < (A * sqrt n)^2 by positivity)
  calc
    _ ≤ x^2 * p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2) hp
    _ ≤ C*n := h
    _ ≤ A^2 * ε * n := mul_le_mul_of_nonneg_right hC hn'.le
    _ = _ := by rw [mul_pow,Real.sq_sqrt hn'.le]; ring

/-- Find the start and stride of an arithmetic progression across the window. -/
private lemma progression (hn : 4 ≤ n) (hk : 1 ≤ k) (hA : 0 < A)
    (hl : 3*(n:ℝ)/8 ≤ μ) (hu : μ+n ≤ (Γ:ℝ)*n)
    (hs : ((k:ℝ)*(2*A+2)) * sqrt n ≤ n/8) :
    ∃ m s : ℕ, 1 ≤ m ∧ 1 ≤ s ∧ m+k*s ≤ Γ*n ∧
      (s:ℝ) ≤ (2*A+2)*sqrt n ∧
      μ - (2*A+2)*sqrt n ≤ m ∧ (m:ℝ) ≤ μ - A*sqrt n ∧
      μ + A*sqrt n ≤ (m:ℝ)+s := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ sqrt n := sqrtn_one (by omega)
  have ht : 0 < A * sqrt n := by positivity
  have hb : (2*A+2)*sqrt n ≤ (n:ℝ)/8 := by
    rw [mul_assoc] at hs
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hs
  let m := ⌊μ - A*sqrt n⌋₊
  let s := ⌊2*A*sqrt n⌋₊ + 2
  have hm : (m:ℝ) ≤ μ - A*sqrt n := Nat.floor_le (by linarith)
  have hm' : μ - A*sqrt n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hs' : 2*A*sqrt n + 1 < (s:ℝ) := by
    unfold s
    push_cast
    linarith only [Nat.lt_floor_add_one (2*A*sqrt n)]
  have hs'' : (s:ℝ) ≤ (2*A+2)*sqrt n := by
    unfold s
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*A*sqrt n),hr]
  refine ⟨m,s,?_,by unfold s; omega,?_,hs'',by linarith,hm,by linarith⟩
  · exact_mod_cast (show 1 ≤ (m:ℝ) by linarith)
  · have hmul := mul_le_mul_of_nonneg_left hs'' (Nat.cast_nonneg k)
    exact_mod_cast (show (m:ℝ)+k*s ≤ (Γ:ℝ)*n by linarith)

private lemma near_mean (hn : 4 ≤ n) (hk : 1 ≤ k) (hA : 0 < A)
    (he : 2^k * ε = 1/2) (hC : C ≤ A^2 * ε)
    (hl : 3*(n:ℝ)/8 ≤ μ) (hu : μ+n ≤ (Γ:ℝ)*n)
    (hs : ((k:ℝ)*(2*A+2)) * sqrt n ≤ n/8) (hv : CrossLaw μ C n P) :
    ∃ i : ℕ, 1 ≤ i ∧ i+k ≤ Γ*n ∧ |(i:ℝ)-μ| ≤ ((k:ℝ)*(2*A+2))*sqrt n ∧
      (1/2)/(2*A+2)^k ≤ |(fwdDiff 1)^[k] P i| * (sqrt n)^k := by
  obtain ⟨m,s,hm,hpos,hend,hs',hm₀,hm₁,hms⟩ := progression hn hk hA hl hu hs
  have ht : 0 < A * sqrt n := by positivity
  have h₀ : |P m| ≤ ε := by
    rw [abs_of_nonneg (hv.prob m).1]
    exact small_tail (n:=n) (by omega) hA hC (hv.prob m).1
      (by linarith : A * sqrt n ≤ μ-m) (hv.below m (by linarith))
  have h₁ (i : ℕ) (hi : m+s ≤ i) : |P i - 1| ≤ ε := by
    have hi' : (m:ℝ)+s ≤ i := by exact_mod_cast hi
    have hp := sub_nonneg.mpr (hv.prob i).2
    rw [abs_sub_comm,abs_of_nonneg hp]
    exact small_tail (n:=n) (by omega) hA hC hp
      (by linarith : A * sqrt n ≤ i-μ) (hv.above i (by linarith))
  have h := contrast hk h₀ h₁
  obtain ⟨i,hmi,hie,hi⟩ := stride m k hpos P
  refine ⟨i,hm.trans hmi,hie.trans hend,?_,?_⟩
  · have hi₁ : (m:ℝ) ≤ i := by exact_mod_cast hmi
    have hi₂ : (i:ℝ)+k ≤ m+(k:ℝ)*s := by exact_mod_cast hie
    have hmul := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg k)
    have hk' := le_mul_of_one_le_left (by positivity : 0 ≤ (2*A+2)*sqrt n)
      (by exact_mod_cast hk : (1:ℝ) ≤ k)
    rw [abs_le]
    constructor <;> linarith only [hi₁,hi₂,hm₀,hm₁,hmul,hk',ht,Nat.cast_nonneg (α:=ℝ) k]
  · rw [div_le_iff₀ (by positivity)]
    rw [he] at h
    have hc : (1:ℝ)/2 ≤ _ := (show (1:ℝ)/2 ≤ 1-1/2 by norm_num).trans h
    refine ((hc.trans hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg s) hs' k) (abs_nonneg _))).trans_eq ?_
    rw [mul_pow]
    ring

/-- The constant-order contrast across a central band gives a matching lower
bound for each fixed order of unit difference. -/
lemma central_bound (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R k : ℕ) (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∃ m : ℕ, 1 ≤ m ∧ m+k ≤ n.choose 2 ∧ |(m:ℝ) - meanAt q n r| ≤ C * Real.sqrt n ∧
        c ≤ |(fwdDiff 1)^[k] (failureProb (Fin n) q r) m| * (Real.sqrt n)^k := by
  obtain ⟨Γ,C,hC,hv⟩ := enclosures hq R
  let ε : ℝ := (1/2)/2^k
  have he : 0 < ε := by unfold ε; positivity
  have he' : 2^k * ε = 1/2 := by unfold ε; field_simp
  let A := sqrt (C/ε)
  have hA : 0 < A := by unfold A; positivity
  have hcost : C ≤ A^2*ε := by
    unfold A
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ he.ne']
  refine ⟨(1/2)/(2*A+2)^k,(k:ℝ)*(2*A+2),by positivity,by positivity,?_⟩
  filter_upwards [hv,eventually_ge_atTop 4,root_scale ((k:ℝ)*(2*A+2))
    (by norm_num : (0:ℝ) < 1/8)] with n h hn hs
  intro r hr
  obtain ⟨hl,hu,hw,hfull⟩ := h r hr
  simp only [lengthAll,Fintype.card_fin] at hl hu hw hfull
  obtain ⟨i,hi,hend,hpos,hbig⟩ := near_mean hn hk hA he' hcost hl hu (by linarith only [hs]) hw
  exact ⟨i,hi,hend.trans hfull.le,hpos,hbig⟩

end SparseColours.Differences
