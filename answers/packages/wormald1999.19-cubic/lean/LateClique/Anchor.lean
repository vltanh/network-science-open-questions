module

public import LateClique.Envelope

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

variable {z : ℝ} {E : Graph (Fin k ⊕ Fin m) → Prop}

def baseIndex (d k : ℕ) := 100*d^2*k

def baseMass (d : ℕ) : ℝ :=
  64 * polyCost d * (100*d^2) * 2^(d-1) * (d-1).factorial

def ample (d : ℕ) : ℝ := max (200*(d:ℝ)^2) (max (exp 1) (baseMass d ^ 2))

def anchor (d k m : ℕ) : ℝ :=
  log (m * log ((m:ℝ)/k)^(d-1) / (baseMass d*k))

lemma base_wide (hd : 3 ≤ d) (hk : 1 ≤ k) : Wide d k (baseIndex d k) :=
  ⟨hd,hk,le_rfl⟩

lemma mass_pos (hd : 3 ≤ d) : 0 < baseMass d := by
  have := polyCost_pos (d:=d) (by omega)
  unfold baseMass
  positivity

lemma ample_one (d : ℕ) : 1 ≤ ample d :=
  le_trans (Real.one_le_exp_iff.mpr zero_le_one)
    ((le_max_left (exp 1) (baseMass d ^ 2)).trans (le_max_right _ _))

lemma ample_fit (hd : 3 ≤ d) (h : ample d*k ≤ m) : baseIndex d k ≤ d*m/2 := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (200*(d:ℝ)^2)
    (max (exp 1) (baseMass d ^ 2))) (Nat.cast_nonneg k)
  have h2 : 200*d^2*k ≤ m := by exact_mod_cast (h1.trans h)
  have h3 : 2*baseIndex d k ≤ m := by
    rw [baseIndex,show 2*(100*d^2*k)=200*d^2*k by ring]
    exact h2
  have h4 := Nat.mul_le_mul_right m (show 1 ≤ d by omega)
  omega

lemma ample_bounds (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    0 < (m:ℝ) ∧ 1 ≤ log ((m:ℝ)/k) ∧ 2*log (baseMass d) ≤ log ((m:ℝ)/k) := by
  have h1 := (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr h
  have h2 := (le_max_right _ _).trans h1
  have he : exp 1 ≤ (m:ℝ)/k := (le_max_left _ (baseMass d ^ 2)).trans h2
  have hm : 0 < (m:ℝ) :=
    (mul_pos (Real.exp_pos 1) (by positivity : 0 < (k:ℝ))).trans_le
      ((le_div_iff₀ (by positivity)).mp he)
  refine ⟨hm,(Real.le_log_iff_exp_le (by positivity)).mpr he,?_⟩
  by_cases hb : baseMass d = 0
  · rw [hb,Real.log_zero,mul_zero]
    exact zero_le_one.trans ((Real.le_log_iff_exp_le (by positivity)).mpr he)
  have hh := Real.log_le_log (sq_pos_of_ne_zero hb) ((le_max_right _ _).trans h2)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  exact hh

lemma anchor_lower (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    log ((m:ℝ)/k) ≤ 2*anchor d k m := by
  obtain ⟨hm,hl,hb⟩ := ample_bounds hk h
  have hp := mass_pos hd
  have hl' := zero_lt_one.trans_le hl
  have hll := Real.log_nonneg hl
  have ha : anchor d k m =
      log ((m:ℝ)/k) + ((d-1:ℕ):ℝ) * log (log ((m:ℝ)/k)) - log (baseMass d) := by
    rw [anchor,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' (by positivity),
      Real.log_pow,Real.log_div hm.ne' (by positivity)]
    ring
  linarith [mul_nonneg (Nat.cast_nonneg (d-1)) hll]

lemma anchor_exp (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    exp (-anchor d k m) = baseMass d*k / (m * log ((m:ℝ)/k)^(d-1)) := by
  obtain ⟨hm,hl,_⟩ := ample_bounds hk h
  have hp := mass_pos hd
  have hl' := zero_lt_one.trans_le hl
  rw [anchor,Real.exp_neg,Real.exp_log (by positivity),inv_div]

lemma anchor_high (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    highMass d m (baseIndex d k) (anchor d k m) := by
  obtain ⟨hm,hl,_⟩ := ample_bounds hk h
  have hp := mass_pos hd
  have hl' := zero_lt_one.trans_le hl
  have ha := anchor_lower hd hk h
  have ha' : 0 ≤ anchor d k m := by linarith
  have hb : log ((m:ℝ)/k)^(d-1) ≤
      2^(d-1) * (d-1).factorial * trunc d (anchor d k m) := by
    have hh := single_le_sum (f := fun j => anchor d k m ^ j / (j.factorial:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (by omega : d-1 < d))
    change _ ≤ trunc d (anchor d k m) at hh
    rw [div_le_iff₀ (by positivity)] at hh
    refine le_trans (pow_le_pow_left₀ hl'.le ha (d-1)) ?_
    rw [mul_pow,mul_assoc,mul_comm ((d-1).factorial:ℝ)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rw [highMass,poisson_eq,anchor_exp hd hk h,baseMass,baseIndex]
  push_cast
  field_simp
  have hq := polyCost_pos (d:=d) (by omega)
  linarith [mul_le_mul_of_nonneg_left hb hq.le]

end LateClique
