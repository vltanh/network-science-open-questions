module

public import RangeTail.Walk
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace RangeTail

/-- The mass at j for a Poisson parameter s. -/
def atom (j : ℕ) (s : ℝ) : ℝ := exp (-s) * s ^ j / (j.factorial : ℝ)

lemma atom_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ atom j s := by
  unfold atom
  positivity

lemma atom_rec (j : ℕ) (s : ℝ) :
    ((j : ℝ) + 1) * atom (j+1) s = s * atom j s := by
  unfold atom
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp

@[simp] lemma cdf_zero (s : ℝ) : cdf 0 s = 0 := by simp [cdf]

@[simp] lemma cdf_one (s : ℝ) : cdf 1 s = exp (-s) := by simp [cdf]

lemma cdf_succ (k : ℕ) (s : ℝ) : cdf (k+1) s = cdf k s + atom k s := by
  unfold cdf atom
  rw [sum_range_succ]

lemma cdf_nonneg (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cdf k s :=
  sum_nonneg fun j _ => atom_nonneg j hs

lemma cdf_le_one (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : cdf k s ≤ 1 := by
  calc
    cdf k s = exp (-s) * ∑ j ∈ range k, s ^ j / (j.factorial : ℝ) := by
      simp only [cdf, mul_sum, mul_div_assoc]
    _ ≤ exp (-s) * exp s := by gcongr; exact sum_le_exp_of_nonneg hs k
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

lemma atom_le_one (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : atom j s ≤ 1 := by
  have h := cdf_le_one (j+1) hs
  rw [cdf_succ] at h
  linarith [cdf_nonneg j hs]

lemma cdf_increment {k l : ℕ} (hkl : k ≤ l) {s : ℝ} (hs : 0 ≤ s) :
    cdf k s ≤ cdf l s ∧ cdf l s - cdf k s ≤ (l : ℝ) - k := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    rw [cdf_succ, Nat.cast_succ]
    constructor <;> linarith [atom_nonneg l hs, atom_le_one l hs]

@[simp] lemma shortage_zero (s : ℝ) : shortage 0 s = 0 := by simp [shortage]

lemma shortage_succ (k : ℕ) (s : ℝ) :
    shortage (k+1) s = shortage k s + cdf (k+1) s := by
  unfold shortage
  rw [sum_range_succ]

@[simp] lemma cdf_parameter_zero (k : ℕ) : cdf (k+1) 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [cdf_succ (k+1),ih]; simp [atom]

@[simp] lemma shortage_parameter_zero (k : ℕ) : shortage k 0 = k := by
  simp [shortage]

lemma shortage_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : shortage k s ≤ k := by
  exact (sum_le_sum (s := range k) (fun j _ => cdf_le_one (j+1) hs)).trans_eq (by simp)

lemma cdf_derivative (k : ℕ) (s : ℝ) : HasDerivAt (cdf (k+1)) (-atom k s) s := by
  induction k with
  | zero =>
    have h := (hasDerivAt_id' s).neg.exp
    simpa [show cdf 1 = _ from funext cdf_one, atom] using h
  | succ k ih =>
    have h := (((hasDerivAt_id' s).neg.exp.mul
      ((hasDerivAt_id' s).pow (k+1))).div_const ((k+1).factorial : ℝ))
    rw [show cdf (k+1+1) = cdf (k+1) + atom (k+1) from funext (cdf_succ _)]
    convert ih.add h using 1
    · ext z
      simp [atom]
    unfold atom
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel, Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul]
    have hj : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    field_simp
    ring

lemma shortage_derivative (k : ℕ) (s : ℝ) : HasDerivAt (shortage k) (-cdf k s) s := by
  induction k with
  | zero =>
    simpa [show shortage 0 = (fun _ => 0) from funext shortage_zero] using
      (hasDerivAt_const (x := s) (0 : ℝ))
  | succ k ih =>
    rw [show shortage (k+1) = shortage k + cdf (k+1) from funext (shortage_succ _),
      cdf_succ, neg_add]
    exact ih.add (cdf_derivative k s)

private lemma difference (f g : ℝ → ℝ) (h : ∀ s, HasDerivAt f (g s) s)
    {s t : ℝ} (hst : s < t) : ∃ x ∈ Set.Ioo s t, f t - f s = g x * (t - s) := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hst
    (continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)).continuousOn (fun x _ => h x)
  exact ⟨x,hx,((eq_div_iff (sub_ne_zero.mpr hst.ne')).mp he).symm⟩

lemma cdf_decrease (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cdf k t ≤ cdf k s ∧ cdf k s - cdf k t ≤ t - s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  cases k with
  | zero => simp [sub_nonneg.mpr hst]
  | succ k =>
    obtain ⟨x,hx,he⟩ := difference _ (fun x => -atom k x) (cdf_derivative k) hlt
    have hx0 := hs.trans hx.1.le
    constructor <;> nlinarith [atom_nonneg k hx0, atom_le_one k hx0]

lemma shortage_tangent (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    shortage k s + cdf k s * (s - t) ≤ shortage k t := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · obtain ⟨x,hx,he⟩ := difference _ (fun x => -cdf k x) (shortage_derivative k) hst
    nlinarith [(cdf_decrease k hs hx.1.le).1]
  · simp
  · obtain ⟨x,hx,he⟩ := difference _ (fun x => -cdf k x) (shortage_derivative k) hts
    nlinarith [(cdf_decrease k (ht.trans hx.1.le) hx.2.le).1]

lemma shortage_lipschitz (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    shortage k s ≤ shortage k t + |s - t| := by
  have h := shortage_tangent k hs ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    nlinarith [cdf_le_one k hs]
  · nlinarith [cdf_nonneg k hs, abs_nonneg (s-t)]

lemma gap_expansion (k x : ℕ) (a : ℝ) :
    gap k a x = shortage k a + cdf k a * (a - x) - (↑(k - x) : ℝ) := by
  have h : (↑(k - x) : ℝ) + ↑(min k x) = k := by exact_mod_cast Nat.sub_add_min_cancel k x
  unfold gap poissonCap
  linarith

lemma gap_at_count (k x : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    gap k a x ≤ shortage k x - (↑(k - x) : ℝ) := by
  rw [gap_expansion]
  linarith [shortage_tangent k ha (Nat.cast_nonneg x)]

lemma gap_le_count (k x : ℕ) {a : ℝ} (ha : 0 ≤ a) : gap k a x ≤ x := by
  have hmin : ((min k x : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast min_le_right k x
  have hadd : (↑(k - x) : ℝ) + ↑(min k x) = k := by exact_mod_cast Nat.sub_add_min_cancel k x
  linarith [gap_at_count k x ha, shortage_le k (Nat.cast_nonneg (α := ℝ) x)]

lemma shortage_formula (k : ℕ) (s : ℝ) :
    shortage (k+1) s = ((k : ℝ) + 1 - s) * cdf (k+1) s + s * atom k s := by
  induction k with
  | zero => simp [shortage_succ, atom]; ring
  | succ k ih =>
    rw [shortage_succ (k+1), ih, cdf_succ (k+1), Nat.cast_succ]
    linarith [atom_rec k s]

lemma gap_le_atom (k x : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    gap (k+1) a x ≤ x * atom k x := by
  apply (gap_at_count (k+1) x ha).trans
  rw [shortage_formula]
  by_cases h : x ≤ k+1
  · rw [Nat.cast_sub h, Nat.cast_succ]
    have h' : (x : ℝ) ≤ k + 1 := by exact_mod_cast h
    nlinarith [cdf_le_one (k+1) (Nat.cast_nonneg (α := ℝ) x)]
  · have h' : (k : ℝ) + 1 < x := by exact_mod_cast not_le.mp h
    nlinarith [cdf_nonneg (k+1) (Nat.cast_nonneg (α := ℝ) x),
      Nat.cast_nonneg (α := ℝ) (k+1-x)]

lemma atom_at_mode {j : ℕ} (hj : 0 < j) {s : ℝ} (hs : 0 ≤ s) :
    atom j s ≤ atom j j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hu : s / j ≤ exp (s / j - 1) := by linarith [add_one_le_exp (s / j - 1)]
  have h := pow_le_pow_left₀ (div_nonneg hs hj'.le) hu j
  rw [div_pow, ← exp_natCast_mul, show (j : ℝ) * (s / j - 1) = s - j by field_simp,
    exp_sub, div_le_div_iff₀ (by positivity) (exp_pos j)] at h
  unfold atom
  rw [exp_neg, exp_neg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  field_simp
  linarith

private lemma atom_neighbours {j r q : ℕ} (hq : q ≤ r) :
    (j : ℝ) * (atom j j - atom (j+q) j) ≤ (q : ℝ) * r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hqr : (q : ℝ) + 1 ≤ r := by exact_mod_cast hq
    have h := atom_rec (j+q) j
    rw [Nat.cast_add] at h
    rw [Nat.cast_succ, ← Nat.add_assoc]
    nlinarith [ih (by omega), atom_le_one (j+q+1) (Nat.cast_nonneg (α := ℝ) j)]

lemma atom_uniform {j r : ℕ} (hr : 0 < r) (hj : r^3 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    atom j s ≤ 2 / (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ)^3 ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj'
  apply (atom_at_mode (by exact_mod_cast hj0) hs).trans
  have hc : ∑ q ∈ range r, (atom j j - 1 / r) ≤ 1 := by
    have h := cdf_le_one (j+r) (Nat.cast_nonneg (α := ℝ) j)
    change (∑ i ∈ range (j+r), atom i j) ≤ 1 at h
    rw [sum_range_add] at h
    refine le_trans (b := ∑ q ∈ range r, atom (j+q) j) (sum_le_sum ?_) ?_
    · intro q hq
      have hqr := (mem_range.mp hq).le
      have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr
      have hx : (j : ℝ) * (atom j j - atom (j+q) j) ≤ j / (r : ℝ) := by
        apply (atom_neighbours hqr).trans
        rw [le_div_iff₀ hr']
        exact le_trans (b := (r : ℝ)^3)
          (by rw [pow_succ, sq]; gcongr) hj'
      rw [← mul_one_div] at hx
      linarith [(mul_le_mul_iff_right₀ hj0).mp hx]
    · exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ =>
        atom_nonneg i (Nat.cast_nonneg (α := ℝ) j))) h
  rw [sum_const, card_range, nsmul_eq_mul, mul_sub, mul_one_div, div_self hr'.ne'] at hc
  rw [le_div_iff₀ hr']
  linarith

/-- Caps above a fixed cutoff contribute at most an arbitrarily small multiple of local time. See `lem:caps`. -/
theorem gap_large {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k > K, ∀ (x : ℕ) (a : ℝ), 0 ≤ a → gap k a x ≤ δ * x := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2 / δ)
  have hr' : 0 < r := by exact_mod_cast (show (0 : ℝ) < r from lt_trans (by positivity) hr)
  have hu : 2 / (r : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).mp hr]
  refine ⟨r^3, ?_⟩
  rintro (_ | k) hk x a ha
  · omega
  · have h := atom_uniform (j := k) hr' (by omega) (Nat.cast_nonneg (α := ℝ) x)
    exact (gap_le_atom k x ha).trans <| by rw [mul_comm δ]; gcongr; exact h.trans hu

end RangeTail
