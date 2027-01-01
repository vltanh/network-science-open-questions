module

public import CliqueSubdivisions.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace CliqueSubdivisions.Histogram

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {R : ℕ}

lemma atom_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ poissonAtom a k := by
  unfold poissonAtom
  positivity

lemma atom_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < poissonAtom a k := by
  unfold poissonAtom
  positivity

lemma atom_sum (a : ℝ) : HasSum (poissonAtom a) 1 := by
  have he : HasSum (fun k : ℕ => a^k / k.factorial) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have h := he.mul_left (Real.exp (-a))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  unfold poissonAtom
  simpa only [← mul_div_assoc] using h

lemma atom_step (a : ℝ) (k : ℕ) :
    poissonAtom a (k+1) * (k+1 : ℝ) = poissonAtom a k * a := by
  have hk : 0 < (k.factorial:ℝ) := by positivity
  unfold poissonAtom
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma atom_first (a : ℝ) :
    HasSum (fun k : ℕ => poissonAtom a k * k) a := by
  have h : HasSum (fun k : ℕ => poissonAtom a (k+1) * (↑(k+1):ℝ)) a := by
    have h₁ := (atom_sum a).mul_right a
    rw [one_mul] at h₁
    apply h₁.congr_fun
    intro k
    rw [Nat.cast_add, Nat.cast_one, atom_step]
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => poissonAtom a k * k) 1).mp h

private lemma atom_second (a : ℝ) :
    HasSum (fun k : ℕ => poissonAtom a k * (k:ℝ)^2) (a^2+a) := by
  have h : HasSum (fun k : ℕ => poissonAtom a (k+1) * (↑(k+1):ℝ)^2) (a^2+a) := by
    have h₁ := ((atom_first a).mul_right a).add ((atom_sum a).mul_right a)
    rw [one_mul, ← sq] at h₁
    apply h₁.congr_fun
    intro k
    rw [Nat.cast_add, Nat.cast_one, sq, ← mul_assoc, atom_step]
    ring
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => poissonAtom a k * (k:ℝ)^2) 1).mp h

lemma hasSum_pair {α β : Type} {f : α → ℝ} {g : β → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun x : α × β => f x.1 * g x.2) (s*t) :=
  hf.mul hg (summable_mul_of_summable_norm (by simpa using hf.summable.abs)
    (by simpa using hg.summable.abs))

private lemma empty_sum (f : (Fin 0 → ℕ) → ℝ) :
    HasSum f (f 0) := by
  apply hasSum_single
  intro y hy
  exact (hy (Subsingleton.elim _ _)).elim

lemma product_sum (f : Fin R → ℕ → ℝ) (v : Fin R → ℝ) (h : ∀ i, HasSum (f i) (v i)) :
    HasSum (fun y : Fin R → ℕ => ∏ i, f i (y i)) (∏ i, v i) := by
  induction R with
  | zero =>
    convert empty_sum (fun y : Fin 0 → ℕ => ∏ i, f i (y i)) using 1
    simp
  | succ R ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (R+1) => ℕ)).hasSum_iff]
    simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] using hasSum_pair (h 0)
      (ih (fun i => f i.succ) (fun i => v i.succ) (fun i => h i.succ))

lemma vector_sum (a : Fin R → ℝ) : HasSum (poissonVector a) 1 := by
  unfold poissonVector
  simpa only [prod_const_one] using
    product_sum (fun i => poissonAtom (a i)) (fun _ => 1) (fun i => atom_sum _)

lemma vector_nonneg {a : Fin R → ℝ} (ha : ∀ i, 0 ≤ a i) (y : Fin R → ℕ) :
    0 ≤ poissonVector a y := prod_nonneg fun i _ => atom_nonneg (ha i) _

/-- Mean and second moment of a linear functional of independent counts. -/
lemma vector_moments (a t : Fin R → ℝ) :
    HasSum (fun y => poissonVector a y * (∑ i, t i * (y i:ℝ))) (∑ i, t i * a i) ∧
    HasSum (fun y => poissonVector a y * (∑ i, t i * (y i:ℝ))^2)
      ((∑ i, t i * a i)^2 + ∑ i, t i^2 * a i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    let b : Fin R → ℝ := fun i => a i.succ
    let u : Fin R → ℝ := fun i => t i.succ
    obtain ⟨h₁,h₂⟩ := ih b u
    have h₀ := vector_sum b
    have h₃ := atom_sum (a 0)
    have h₄ := atom_first (a 0)
    have h₅ := atom_second (a 0)
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (R+1) => ℕ)).hasSum_iff]
      have h := ((hasSum_pair h₄ h₀).mul_left (t 0)).add (hasSum_pair h₃ h₁)
      rw [mul_one, one_mul] at h
      rw [Fin.sum_univ_succ]
      apply h.congr_fun
      intro y
      simp only [Function.comp_apply, Fin.consEquiv_apply, poissonVector, Fin.sum_univ_succ,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, b, u]
      ring
    · rw [← (Fin.consEquiv (fun _ : Fin (R+1) => ℕ)).hasSum_iff]
      have h := (((hasSum_pair h₅ h₀).mul_left (t 0 ^ 2)).add
        ((hasSum_pair h₄ h₁).mul_left (2 * t 0))).add (hasSum_pair h₃ h₂)
      rw [mul_one, one_mul] at h
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      convert h using 1
      · funext y
        simp only [Function.comp_apply, Fin.consEquiv_apply, poissonVector, Fin.sum_univ_succ,
          Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, b, u]
        ring
      · unfold b u
        ring

/-- Expected square error of a shifted count, with a rounding allowance. -/
lemma shift_sum (a t : Fin R → ℝ) (d l : ℝ) :
    HasSum (fun y => poissonVector a y *
      (((d + (∑ i, t i * (y i:ℝ)) - l)^2 + 1) / l)) (shiftCost a t d l) := by
  obtain ⟨h₁,h₂⟩ := vector_moments a t
  have h := ((h₂.add (h₁.mul_left (2*(d-l)))).add
    ((vector_sum a).mul_left ((d-l)^2+1))).div_const l
  convert h using 1
  · funext y
    ring
  · unfold shiftCost
    ring

variable {Ω : Type} {p q r : Ω → ℝ}

lemma variation_nonneg (p q : Ω → ℝ) : 0 ≤ variation p q :=
  div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)

lemma variation_triangle (hp : Summable p) (hq : Summable q) (hr : Summable r) :
    variation p r ≤ variation p q + variation q r := by
  have h := (hp.sub hr).abs.tsum_le_tsum (fun y => abs_sub_le (p y) (q y) (r y))
    ((hp.sub hq).abs.add (hq.sub hr).abs)
  rw [(hp.sub hq).abs.tsum_add (hq.sub hr).abs] at h
  unfold variation
  rw [← add_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- A common subprobability of mass c gives a variation bound 1-c. -/
lemma variation_loss (hp : HasSum p 1) (hq : HasSum q 1) (hq₀ : ∀ y, 0 ≤ q y)
    (c : ℝ) {b : Ω → ℝ} {B : ℝ} (hb : HasSum b B)
    (h : ∀ y, c * q y ≤ p y ∧ p y - c * q y ≤ b y) :
    variation q p ≤ B := by
  have hc : HasSum (fun y => c * q y) c := by simpa using hq.mul_left c
  have hc₁ : c ≤ 1 := hasSum_le (fun y => (h y).1) hc hp
  have hd : 1 - c ≤ B := hasSum_le (fun y => (h y).2) (hp.sub hc) hb
  have h₁ (y : Ω) : |q y - p y| ≤ q y - c * q y + (p y - c * q y) := by
    rw [abs_le]
    have hq₁ := mul_le_of_le_one_left (hq₀ y) hc₁
    constructor <;> linarith only [hq₁, (h y).1]
  have h₂ := hasSum_le h₁ ((hq.sub hp).summable.abs.hasSum) ((hq.sub hc).add (hp.sub hc))
  unfold variation
  linarith only [h₂, hd]

end

end CliqueSubdivisions.Histogram
