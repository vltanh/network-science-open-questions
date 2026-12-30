module

public import SparseColours.RepeatCorrectionTransfer
public import SparseColours.DifferenceDefs
public import SparseColours.VectorEarly
public import SparseColours.RepeatEdges
public import SparseColours.LocalLower

/-! The leading correction to the distribution of the first failure for proper colourings. -/

@[expose] public section
open Filter
open scoped Classical
noncomputable section

namespace SparseColours

open Occ

namespace Correction

variable {q n Γ k d : ℕ} [NeZero q]

private lemma atom_bounds (i : ℕ) :
    0 ≤ atom (failureProb (Fin n) q 0) i ∧ atom (failureProb (Fin n) q 0) i ≤ 1 :=
  ⟨sub_nonneg.mpr (failure_mono q _ 0 (Nat.le_succ i)),
    (sub_le_self _ (failure_bounds _ q 0 i).1).trans (failure_bounds _ q 0 _).2⟩

/-- At small edge counts both consecutive crossing masses are at most the
probability of an early obstruction. At linear counts use the second difference. -/
private lemma variation (diff : SharpDifferences) (hq : 3 ≤ q) (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i+2 ≤ Γ*n →
      let P := failureProb (Fin n) q 0
      |atom P i - atom P (i+1)| ≤ C/n := by
  obtain ⟨c,hc,hd⟩ := diff.failure 256 Γ
  let B := penalty 1 * (2 * ((paletteExcess q).factorial:ℝ))
  have hb : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (by positivity)
  refine ⟨B + 2*c^2, by positivity, ?_⟩
  filter_upwards [hd,eventually_ge_atTop 512,eventually_ge_atTop (2*Γ+2)] with n h hn hlen
  intro i hi P
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases hs : n ≤ 256*i
  · have hh := h q hq 0 i 2 (by omega) (by omega) hs hi
    rw [abs_sub_comm]
    refine hh.trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_ofNat, ← mul_div_assoc, mul_comm (c^2)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hb) (Nat.cast_nonneg n)
  · have hL := hi.trans (many_edges hlen).le
    have hh := VectorLaw.early_simple (V:=Fin n) (m:=i+2) hq
      (by simp; omega) (by simp; omega) (by simpa [lengthAll])
    rw [Fintype.card_fin] at hh
    have hpow : (n:ℝ) ≤ (n:ℝ)^paletteExcess q :=
      (pow_one _).symm.le.trans (pow_le_pow_right₀ hn' (VectorLaw.excess_positive hq))
    have hP : P (i+2) ≤ B/n :=
      hh.trans (div_le_div_of_nonneg_left hb (by linarith) hpow)
    have h₁ : 0 ≤ atom P i := (atom_bounds i).1
    have h₂ : 0 ≤ atom P (i+1) := (atom_bounds (i+1)).1
    have hsum : atom P i + atom P (i+1) ≤ P (i+2) := by
      unfold atom
      have hp : 0 ≤ P i := (failure_bounds _ _ _ _).1
      linarith only [hp]
    refine le_trans ?_ (hP.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)))
    rw [abs_sub_le_iff]
    constructor <;> linarith only [h₁,h₂,hsum]

/-- A repeated pair cannot invalidate a proper colouring. -/
private lemma proper_step (step : RepeatStep) (hn : 2 ≤ n) (hL : Γ*n ≤ n.choose 2)
    (q : ℕ) [NeZero q] (k d : ℕ) (hk : k < Γ*n) :
    (n.choose 2:ℝ) * (mixedSurvival q n 0 k (d+1) - mixedSurvival q n 0 (k+1) d) =
      k * gap (mixedSurvival q n 0) k d := by
  have h := step Γ n hn q 0 k d (hk.trans_le hL) hk.le
  simp only [Nat.cast_zero, mul_zero, zero_mul] at h
  exact (sub_eq_zero.mp (le_antisymm h.2 h.1)).symm

private lemma suffix_error {A z : ℝ} (hA : 0 ≤ A) (hn : 2 ≤ n)
    (hd : d ≤ Γ*n) (he : (n.choose 2:ℝ) * |z| ≤ d * A) :
    |z| ≤ 4 * Γ * A / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : (n:ℝ)^2 ≤ 4 * (n.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [show (2:ℝ) ≤ n by exact_mod_cast hn]
  have hd' : (d:ℝ) ≤ Γ*n := by exact_mod_cast hd
  apply (le_div_iff₀ hn').mpr
  apply (mul_le_mul_iff_right₀ hn').mp
  linarith only [he, mul_le_mul_of_nonneg_right hh (abs_nonneg z),
    mul_le_mul_of_nonneg_right hd' hA]

/-- The triangular coefficient divided by the number of available pairs is
bounded throughout the linear range. -/
private lemma scale_error {A x z : ℝ} (hA : 0 ≤ A) (hn : 2 ≤ n) {t : ℕ} (ht : t ≤ Γ*n)
    (he : |(n.choose 2:ℝ) * x - (t.choose 2:ℝ) * z| ≤ (t.choose 2:ℝ) * (4 * Γ * A / n)) :
    |x - (t.choose 2:ℝ) / (n.choose 2:ℝ) * z| ≤ (1 + 16 * (Γ:ℝ)^3 * A) / n := by
  have hN : 0 < (n.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hb : (t.choose 2:ℝ) ≤ 4 * (Γ:ℝ)^2 * (n.choose 2:ℝ) := by
    refine (show (t.choose 2:ℝ) ≤ (t:ℝ)^2 by exact_mod_cast Nat.choose_le_pow t 2).trans ?_
    have h := cap_size (V:=Fin n) (Γ:=Γ) (L:=t) (by simpa) (by simpa)
    simpa [lengthAll] using h
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    _ = |(n.choose 2:ℝ) * x - (t.choose 2:ℝ) * z| := by
      rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN, mul_sub, ← mul_assoc,
        mul_div_cancel₀ _ hN.ne']
    _ ≤ _ := he
    _ ≤ 4 * (Γ:ℝ)^2 * (n.choose 2:ℝ) * (4 * Γ * A / n) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (n.choose 2:ℝ) * (16 * (Γ:ℝ)^3 * A / n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)) hN.le

/-- Estimate the change in survival from replacing fresh edges by independent draws. -/
theorem estimate (step : RepeatStep) (hn : 2 ≤ n) (hL : Γ*n ≤ n.choose 2)
    {C : ℝ} (hc : 0 < C)
    (hv : ∀ i : ℕ, i+2 ≤ Γ*n →
      let P := failureProb (Fin n) q 0
      |atom P i - atom P (i+1)| ≤ C/n)
    {m : ℕ} (hm : m+1 ≤ Γ*n) :
    let P := failureProb (Fin n) q 0
    0 ≤ P (m+1) - drawFailure q n 0 (m+1) ∧
    |P (m+1) - drawFailure q n 0 (m+1) -
        ((m+1).choose 2:ℝ) / (n.choose 2:ℝ) * (P (m+1) - P m)| ≤
      (1 + 16 * (Γ:ℝ)^3 * (Γ*C + 1)) / n := by
  intro P
  let S := mixedSurvival q n 0
  let A := Γ*C + 1
  have hA : 0 ≤ A := by unfold A; positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : 0 < (n.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hs := proper_step step hn hL q
  have hz (k : ℕ) (hk : k+1 ≤ Γ*n) : gap S k 0 = atom P k := by
    have ht := hk.trans hL
    unfold S gap P atom
    rw [Repeated.mixed_simple q 0 (show k ≤ n.choose 2 by omega),Repeated.mixed_simple q 0 ht]
    ring
  have ha (k i : ℕ) (hk : k ≤ i) (hi : i+2 ≤ Γ*n) :
      (k:ℝ) * |atom P i - atom P (i+1)| + 1 ≤ A := by
    have hk' : (k:ℝ) ≤ Γ*n := by exact_mod_cast (show k ≤ Γ*n by omega)
    refine (add_le_add (mul_le_mul hk' (hv i hi) (abs_nonneg _) (by positivity)) le_rfl).trans ?_
    rw [mul_assoc,mul_div_cancel₀ _ hn'.ne']
  have he (k d : ℕ) (h : k+d = m) : 0 ≤ gap S k d ∧ |gap S k d - atom P m| ≤ 4*Γ*A/n := by
    have hx := gap_estimate hN (Nat.cast_le.mpr hL) hs hz atom_bounds ha k d (by omega)
    rw [h] at hx
    exact ⟨hx.1,suffix_error hA hn (by omega) hx.2⟩
  have hx := diagonal hN hs hm he
  have hh : mixedSurvival q n 0 0 (m+1) - mixedSurvival q n 0 (m+1) 0 =
      P (m+1) - drawFailure q n 0 (m+1) := by
    rw [Repeated.mixed_base,Repeated.mixed_simple q 0 (hm.trans hL)]
    unfold drawFailure P
    ring
  rw [hh] at hx
  exact ⟨hx.1,scale_error hA hn hm hx.2⟩

end Correction

/-- Proper colouring has a nonnegative correction with leading term equal to
the expected number of colliding pairs of draws times the simple crossing mass. -/
theorem repeat_correction (step : RepeatStep) (diff : SharpDifferences) : RepeatCorrection := by
  intro q _ hq Γ
  obtain ⟨C,hC,h⟩ := Correction.variation diff hq Γ
  refine ⟨1 + 16 * (Γ:ℝ)^3 * (Γ*C + 1),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*Γ+2)] with n hv hn
  exact fun _ hm => Correction.estimate step (by omega) (many_edges hn).le hC hv hm

/-- In every fixed multiple of the window width around the mean, the difference
between the distribution functions attains the square-root scale. -/
theorem repeat_correction_lower (corr : RepeatCorrection) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (B : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m:ℝ) - meanAt q n 0| ≤ B * Real.sqrt n →
      b / Real.sqrt n ≤ failureProb (Fin n) q 0 (m+1) - drawFailure q n 0 (m+1) := by
  obtain ⟨Γ,_,_,hv⟩ := enclosures hq 0
  obtain ⟨c,C,δ,hc,hC,hδ,hs⟩ := local_mass q hq 0
  obtain ⟨D,_,he⟩ := corr q hq Γ
  let a := c * Real.exp (-C * B^2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a/32,by positivity,?_⟩
  filter_upwards [hv,hs,he,root_scale B hδ,root_scale B (by norm_num : (0:ℝ) < 1/8),
    root_scale D (show 0 < a/32 by positivity),eventually_ge_atTop 2] with n h h₁ h₂ h₃ h₄ h₅ hn
  intro m hm
  have hn' : (0:ℝ) < n := by positivity
  have hN : 0 < (n.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hl := (h 0 (by simp)).lower
  have hu := (h 0 (by simp)).upper
  rw [Fintype.card_fin] at hl hu
  have hlow : (n:ℝ)/4 ≤ m := by linarith only [hl,(abs_le.mp hm).1,h₄]
  have hm' : m+1 ≤ Γ*n := by
    have ht : (m:ℝ)+1 ≤ Γ*n := by
      linarith only [hu,(abs_le.mp hm).2,h₄,show (2:ℝ) ≤ n by exact_mod_cast hn]
    exact_mod_cast ht
  have hcoef : (1:ℝ)/16 ≤ ((m+1).choose 2:ℝ) / (n.choose 2:ℝ) := by
    rw [le_div_iff₀ hN,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_succ]
    linarith only [pow_le_pow_left₀ (by positivity) hlow 2, hn', Nat.cast_nonneg (α:=ℝ) m]
  have hmass : a / Real.sqrt n ≤ failureProb (Fin n) q 0 (m+1) - failureProb (Fin n) q 0 m := by
    refine le_trans ?_ (h₁ 0 (by simp) m (hm.trans h₃)).1
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_monotone
    rw [le_div_iff₀ hn']
    have ht := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hn'.le] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hC.le]
  have herr : D / (n:ℝ) ≤ a/32 / Real.sqrt n :=
    (div_le_div_iff₀ hn' (by positivity)).mpr h₅
  have hx := mul_le_mul hcoef hmass (by positivity) (by positivity)
  rw [div_right_comm a 32] at herr ⊢
  linarith only [hx, herr, (abs_le.mp (h₂ m hm').2).1]

end SparseColours
