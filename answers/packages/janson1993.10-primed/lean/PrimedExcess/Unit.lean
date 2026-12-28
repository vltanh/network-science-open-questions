module

public import PrimedExcess.Index

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace PrimedExcess


private def agree (n : ℕ) (f g : S) : Prop :=
  ∀ i < n, coeff i f = coeff i g

private lemma agree.refl (n : ℕ) (f : S) : agree n f f := fun _ _ => rfl

private lemma agree.add {n : ℕ} {f g u v : S} (h : agree n f g) (k : agree n u v) :
    agree n (f+u) (g+v) := by
  intro i hi
  rw [map_add, map_add, h i hi, k i hi]

private lemma agree.sub {n : ℕ} {f g u v : S} (h : agree n f g) (k : agree n u v) :
    agree n (f-u) (g-v) := by
  intro i hi
  rw [map_sub, map_sub, h i hi, k i hi]

private lemma agree.mul {n : ℕ} {f g u v : S} (h : agree n f g) (k : agree n u v) :
    agree n (f*u) (g*v) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have hh := mem_antidiagonal.mp hp
  rw [h p.1 (by omega), k p.2 (by omega)]

private lemma agree.shift {n : ℕ} {f g : S} (h : agree n f g) :
    agree (n+1) (X*f) (X*g) := by
  intro i hi
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ i => rw [coeff_succ_X_mul, coeff_succ_X_mul, h i (by omega)]

private lemma fixed (T : S → S)
    (ht : ∀ n f g, agree n f g → agree (n+1) (T f) (T g)) :
    ∃ f, T f = f := by
  let F (n : ℕ) := T^[n] (0:S)
  have hg (n k : ℕ) (hk : n ≤ k) : agree n (F n) (F k) := by
    induction n generalizing k with
    | zero => exact fun _ hi => False.elim (by omega)
    | succ n ih =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      simp only [F, iterate_succ_apply']
      exact ht n _ _ (ih k (by omega))
  let f := PowerSeries.mk (fun i => coeff i (F (i+1)))
  refine ⟨f, PowerSeries.ext fun n => ?_⟩
  have hh : agree n f (F n) := by
    intro i hi
    exact (coeff_mk _ _).trans (hg (i+1) n hi i (by omega))
  have hu := ht n _ _ hh n (by omega)
  simpa only [f, coeff_mk, F, iterate_succ_apply'] using hu

private def average (J : S) : S := PowerSeries.mk fun n => 3 * coeff n J / ((n:ℚ)+3)

private def first (H : S) : S := 1 + X * H

private def nextTerm (H : S) : S :=
  let J := first H
  C (1/6:ℚ) * (((12*X + 4*average J)*(J*J) - 12*J) - 3*(X*(H*H)))

private lemma advance (n : ℕ) (f g : S) (h : agree n f g) :
    agree (n+1) (nextTerm f) (nextTerm g) := by
  have h₁ : agree (n+1) (first f) (first g) := (agree.refl _ _).add h.shift
  have h₂ : agree (n+1) (average (first f)) (average (first g)) := by
    intro i hi
    simp only [average, coeff_mk, h₁ i hi]
  have h₃ := (agree.refl (n+1) (12*X:S)).add ((agree.refl _ 4).mul h₂)
  exact (agree.refl _ _).mul (((h₃.mul (h₁.mul h₁)).sub ((agree.refl _ 12).mul h₁)).sub
    ((agree.refl _ 3).mul (h.mul h).shift))

lemma coeff_D (f : S) (d : ℕ) : coeff d (D f) = (d:ℚ) * coeff d f := by
  cases d with
  | zero => simp [D, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [D, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- An adapted pair exists by a coefficient contraction. See `thm:construction`. -/
theorem construction : ∃ V J : S, adapted V J := by
  obtain ⟨H,hh⟩ := fixed nextTerm advance
  have hc : coeff 0 (first H) = 1 := by simp [first, coeff_zero_eq_constantCoeff_apply]
  refine ⟨average (first H), first H, ?_, hc, ?_, ?_⟩
  · norm_num [average, hc]
  · ext n
    rw [coeff_D, coeff_ofNat_mul, map_sub]
    simp only [average, coeff_mk]
    field_simp
    ring
  · have h6 := congrArg (fun u : S => 6*u) hh
    have hi : (6:S) * C (1/6:ℚ) = 1 := by
      have h := congrArg (C : ℚ →+* S) (show (6:ℚ) * (1/6) = 1 by norm_num)
      rw [map_mul, map_ofNat, map_one] at h
      exact h
    simp only [nextTerm, ← mul_assoc, hi, one_mul] at h6
    unfold A K
    generalize average (first H) = V at *
    unfold first at *
    linear_combination -X * h6

/-- The coefficient of degree one fixes the leading polynomial term. See `lem:initial`. -/
theorem initial (V J : S) (h : adapted V J) : coeff 1 V = -1 := by
  obtain ⟨hv,hj,hd,ha⟩ := h
  have h₁ := congrArg (coeff 1) hd
  rw [coeff_D, coeff_ofNat_mul, map_sub] at h₁
  have h₂ := congrArg (coeff 1) ha
  rw [coeff_zero_eq_constantCoeff_apply] at hv hj
  norm_num [A, K, map_sub, map_add, sq, coeff_one_mul, hv, hj, map_ofNat] at h₁ h₂
  linarith

end PrimedExcess
