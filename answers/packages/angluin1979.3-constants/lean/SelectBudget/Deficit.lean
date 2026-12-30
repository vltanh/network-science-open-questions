module

public import SelectBudget.Weights

@[expose] public section
open Finset
open Real
open scoped Classical
noncomputable section

namespace SelectBudget


private lemma zeroW (m : GoalKind) : weight m 0 = 0 := by
  cases m <;> simp [weight, oddWeight]

private lemma survivalNonneg (p : ℕ → ℕ → ℝ) (hp : valid p) (t j : ℕ) :
    0 ≤ survival p t j := by
  induction t generalizing j with
  | zero => cases j <;> simp [survival]
  | succ t ih =>
    cases j with
    | zero => simp [survival]
    | succ j =>
      rw [survival]
      exact add_nonneg (mul_nonneg (hp t j).1 (ih j))
        (mul_nonneg (sub_nonneg.mpr (hp t j).2) (ih (j+1)))

private lemma survivalMono (p : ℕ → ℕ → ℝ) (hp : valid p) (t : ℕ) :
    Monotone (survival p t) := by
  induction t with
  | zero =>
    apply monotone_nat_of_le_succ
    intro i
    cases i <;> simp [survival]
  | succ t ih =>
    apply monotone_nat_of_le_succ
    intro i
    cases i with
    | zero =>
      rw [survival]
      exact survivalNonneg p hp _ _
    | succ i =>
      rw [survival, survival]
      nlinarith only [mul_nonneg (hp t i).1 (sub_nonneg.mpr (ih i.le_succ)),
        mul_nonneg (sub_nonneg.mpr (hp t (i+1)).2) (sub_nonneg.mpr (ih (i+1).le_succ))]

private lemma smaller (p q : ℕ → ℕ → ℝ) (hp : valid p) (hq : valid q)
    (t j : ℕ) (h : ∀ s i, i < j → p s i ≤ q s i) :
    survival q t j ≤ survival p t j := by
  induction t generalizing j with
  | zero => cases j <;> simp [survival]
  | succ t ih =>
    cases j with
    | zero => simp [survival]
    | succ j =>
      rw [survival, survival]
      have m := survivalMono q hq t j.le_succ
      have a := ih j (fun s i hi => h s i (by omega))
      have b := ih (j+1) h
      nlinarith only [mul_nonneg (sub_nonneg.mpr (h t j j.lt_succ_self))
        (sub_nonneg.mpr m), mul_nonneg (hp t j).1 (sub_nonneg.mpr a),
        mul_nonneg (sub_nonneg.mpr (hp t j).2) (sub_nonneg.mpr b)]

private def kernel (m : GoalKind) (D : ℝ) (_ i : ℕ) : ℝ := min 1 (rate m i / D)

private lemma validKernel (m : GoalKind) (D : ℝ) (hD : 1 ≤ D) :
    valid (kernel m D) := by
  intro t i
  have r := weights m i
  exact ⟨le_min zero_le_one (div_nonneg (by linarith [r.1,r.2.1]) (by linarith)),
    min_le_left _ _⟩

private lemma exactStep (m : GoalKind) (D : ℝ) (t i : ℕ) (h : rate m i ≤ D)
    (hD : 1 ≤ D) :
    kernel m D t i * weight m i + (1-kernel m D t i) * weight m (i+1) =
      (1-1/D) * weight m (i+1) := by
  have d : 0 < D := by linarith
  rw [kernel, min_eq_right ((div_le_one d).mpr h)]
  field_simp
  linarith [(weights m i).2.2.1]

private lemma upperKernel (m : GoalKind) (D : ℝ) (hD : 1 ≤ D) (t j : ℕ)
    (hc : ∀ i, i < j → rate m i ≤ D) :
    survival (kernel m D) t j ≤ scale m D t j := by
  unfold scale
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => simp [survival,zeroW]
    | succ j => simpa [survival] using (weights m j).1
  | succ t ih =>
    cases j with
    | zero => simp [survival,zeroW]
    | succ j =>
      rw [survival, pow_succ]
      obtain ⟨pl,pu⟩ := validKernel m D hD t j
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_left (ih j (fun i hi => hc i (by omega))) pl)
        (mul_le_mul_of_nonneg_left (ih (j+1) hc) (sub_nonneg.mpr pu))) ?_
      rw [mul_assoc, ← exactStep m D t j (hc j j.lt_succ_self) hD]
      exact le_of_eq (by ring)

/-- A lower bound on progress yields a survival upper bound. See `thm:upper`. -/
theorem upper (m : GoalKind) (D : ℝ) (hD : 1 ≤ D)
    (p : ℕ → ℕ → ℝ) (hp : valid p) (t j : ℕ)
    (h : ∀ s i, i < j → rate m i / D ≤ p s i) :
    survival p t j ≤ scale m D t j := by
  have d : 0 < D := by linarith
  have hc : ∀ i, i < j → rate m i ≤ D := fun i hi =>
    (div_le_one d).mp ((h 0 i hi).trans (hp 0 i).2)
  exact (smaller (kernel m D) p (validKernel m D hD) hp t j
    (fun s i hi => (min_le_right _ _).trans (h s i hi))).trans (upperKernel m D hD t j hc)

private lemma varianceStep (m : GoalKind) (D : ℝ) (t i : ℕ) (h : rate m i ≤ D)
    (hD : 1 ≤ D) :
    kernel m D t i * (weight m i ^ 2 - weight m i) +
      (1-kernel m D t i) * (weight m (i+1)^2 - weight m (i+1)) ≤
      (1-1/D)^2 * (weight m (i+1)^2 - weight m (i+1)) := by
  have d : 0 < D := by linarith
  obtain ⟨o,rr,eq,_⟩ := weights m i
  have dr : weight m (i+1) - weight m i ≤ 1 := by
    by_contra! hc
    nlinarith only [eq,rr, mul_pos (show 0 < rate m i by linarith)
      (sub_pos.mpr hc)]
  have aux : 0 ≤ weight m (i+1) *
      (D * (1 - (weight m (i+1) - weight m i)) + (weight m (i+1)-1)) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg d.le (sub_nonneg.mpr dr)) (by linarith))
  rw [kernel, min_eq_right ((div_le_one d).mpr h)]
  field_simp
  linarith only [aux, congrArg (fun x : ℝ =>
    D * x * (weight m (i+1) + weight m i - 1)) eq]

private def poly (x q a : ℝ) : ℝ := (2*x-x^2)*q*a - x^2*q^2*(a^2-a)

private lemma minorant (m : GoalKind) (D : ℝ) (hD : 1 ≤ D) (x : ℝ) (t j : ℕ)
    (hc : ∀ i, i < j → rate m i ≤ D) :
    poly x ((1-1/D)^t) (weight m j) ≤ survival (kernel m D) t j := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => simp [survival,zeroW,poly]
    | succ j =>
      rw [survival, pow_zero, poly]
      nlinarith only [sq_nonneg (1 - x * weight m (j+1))]
  | succ t ih =>
    cases j with
    | zero => simp [survival,zeroW,poly]
    | succ j =>
      rw [survival, pow_succ]
      obtain ⟨pl,pu⟩ := validKernel m D hD t j
      refine le_trans ?_ (add_le_add
        (mul_le_mul_of_nonneg_left (ih j (fun i hi => hc i (by omega))) pl)
        (mul_le_mul_of_nonneg_left (ih (j+1) hc) (sub_nonneg.mpr pu)))
      have e := exactStep m D t j (hc j j.lt_succ_self) hD
      have v := varianceStep m D t j (hc j j.lt_succ_self) hD
      generalize (1-1/D)^t = q
      unfold poly
      linarith only [congrArg (fun y : ℝ => (2*x-x^2)*q*y) e,
        mul_le_mul_of_nonneg_left v (mul_nonneg (sq_nonneg x) (sq_nonneg q))]

/-- An upper bound near zero gives a converse even from larger deficits. See `thm:lower`. -/
theorem lower (m : GoalKind) (D : ℝ) (hD : 1 ≤ D)
    (p : ℕ → ℕ → ℝ) (hp : valid p) (t j k : ℕ) (hk : k ≤ j)
    (h : ∀ s i, i < k → p s i ≤ rate m i / D)
    (hc : ∀ i, i < k → rate m i ≤ D) :
    scale m D t k / (1 + scale m D t k) ≤ survival p t j := by
  have d : 0 < D := by linarith
  have small := smaller p (kernel m D) hp (validKernel m D hD) t k
    (fun s i hi => le_min (hp s i).2 (h s i hi))
  refine le_trans ?_ (small.trans (survivalMono p hp t hk))
  let a := weight m k
  let b := (1 - 1/D)^t
  have ha : 0 ≤ a := by
    unfold a
    cases k with
    | zero => simp [zeroW]
    | succ k => linarith only [(weights m k).1]
  have hb : 0 ≤ b := pow_nonneg (sub_nonneg.mpr ((div_le_one d).mpr hD)) _
  refine le_trans ?_ (minorant m D hD (1/(1+b*a)) t k hc)
  change b*a/(1+b*a) ≤ poly (1/(1+b*a)) b a
  unfold poly
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg b) ha]

end SelectBudget
