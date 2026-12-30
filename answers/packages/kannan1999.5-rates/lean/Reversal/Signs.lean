module

public import Reversal.Coupling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Reversal


open scoped BigOperators

private theorem advance {V : Type} [Fintype V] (p : V → V → ℝ) (x : V) (t : ℕ) (f : V → ℝ) :
    moment (row p x (t+1)) f = moment (row p x t) (fun z => moment (p z) f) := by
  simp only [moment, row, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem pmfRow {V : Type} [Fintype V] (p : V → V → ℝ)
    (valid : ∀ y, law (p y)) (x : V) (t : ℕ) : law (row p x t) := by
  induction t with
  | zero =>
    refine ⟨?_, by simp [row]⟩
    intro y
    simp only [row]
    split <;> norm_num
  | succ t ih =>
    refine ⟨fun y => sum_nonneg fun z _ => mul_nonneg (ih.1 z) ((valid z).1 y), ?_⟩
    simp only [row]
    rw [sum_comm]
    simp_rw [← mul_sum,fun z => (valid z).2,mul_one]
    exact ih.2

private theorem meanStep {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V) :
    moment (p x) (totalSign h) = (1-1/B)*totalSign h x := by
  have bp : 0 < B := by linarith [rules.pos]
  have k := rules.rule x id
  have form (i : I) : totalSign h x - 2*h i x - totalSign h x = -(2*h i x) := by ring
  simp only [id_eq,form,sum_neg_distrib,← mul_sum] at k
  apply mul_left_cancel₀ bp.ne'
  rw [← mul_assoc,show B*(1-1/B) = B-1 from by field_simp]
  unfold totalSign
  unfold totalSign at k
  linarith

private theorem squareStep {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V) :
    moment (p x) (fun y => (totalSign h y)^2) =
      (1-2/B)*(totalSign h x)^2 + 2/B*Fintype.card I := by
  have bp : 0 < B := by linarith [rules.pos]
  have k := rules.rule x (fun a => a^2)
  have form (i : I) :
      (totalSign h x - 2*h i x)^2 - (totalSign h x)^2 =
        4 - 4*totalSign h x * h i x := by
    linarith only [rules.sign i x]
  simp_rw [form] at k
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at k
  apply mul_left_cancel₀ bp.ne'
  rw [mul_add,← mul_assoc,← mul_assoc,show B*(1-2/B) = B-2 from by field_simp,
    show B*(2/B) = 2 from by field_simp]
  unfold totalSign at *
  linarith

private theorem centered {V : Type} [Fintype V] (p f : V → ℝ)
    (v : law p) (a : ℝ) (ha : moment p f = a) :
    moment p (fun y => (f y-a)^2) = moment p (fun y => (f y)^2) - a^2 := by
  unfold moment at *
  have eq (y : V) : p y * (f y-a)^2 =
      p y*(f y)^2 - 2*a*(p y*f y) + a^2*p y := by ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,v.2,ha]
  ring

/-- The sum of the distinguished signs has an explicit mean and a uniform variance bound. See `lem:moments`. -/
theorem moments {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V)
    (start : ∀ i, h i x = 1) (t : ℕ) :
    let u := (Fintype.card I : ℝ) * (1 - 1/B)^t
    law (row p x t) ∧ moment (row p x t) (totalSign h) = u ∧
    moment (row p x t) (fun y => (totalSign h y-u)^2) ≤ Fintype.card I := by
  dsimp only
  let m := (Fintype.card I : ℝ)
  have pos : 0 < B := by linarith [rules.pos]
  have v := pmfRow p rules.pmf x
  have init : totalSign h x = m := by simp [totalSign,m,start]
  have hmean : ∀ k : ℕ, moment (row p x k) (totalSign h) = m * (1 - 1/B)^k := by
    intro k
    induction k with
    | zero => simp [moment,row,init]
    | succ k ih =>
      rw [advance,pow_succ]
      simp_rw [meanStep p h B rules]
      unfold moment at ih ⊢
      simp_rw [mul_left_comm (row p x k _) (1-1/B)]
      rw [← mul_sum,ih]
      ring
  refine ⟨v t,hmean t,?_⟩
  rw [centered _ _ (v t) _ (hmean t)]
  change moment (row p x t) _ - (m*(1-1/B)^t)^2 ≤ m
  induction t with
  | zero => simp [moment,row,init,m]
  | succ t ih =>
    rw [advance]
    simp_rw [squareStep p h B rules]
    have eq (z : V) :
        row p x t z * ((1-2/B)*(totalSign h z)^2 + 2/B*Fintype.card I) =
          (1-2/B)*(row p x t z * (totalSign h z)^2) +
            2/B * m * row p x t z := by unfold m; ring
    unfold moment at ih ⊢
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,← mul_sum,(v t).2,pow_succ (1-1/B) t]
    have nonneg : 0 ≤ 1 - 2/B := sub_nonneg.mpr ((div_le_one pos).mpr rules.pos)
    simp only [show 2/B = 2*(1/B) from by ring] at nonneg ⊢
    linarith only [mul_le_mul_of_nonneg_left ih nonneg,
      sq_nonneg (m * (1-1/B)^t * (1/B))]

/-- Low overlap with any comparison law whose sign sum has a small second moment. See `thm:obstruction`. -/
theorem obstruction {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V)
    (start : ∀ i, h i x = 1) (t : ℕ) (q : V → ℝ) (hq : law q)
    (variance : moment q (fun y => (totalSign h y)^2) ≤ Fintype.card I) :
    ((Fintype.card I : ℝ) * (1 - 1/B)^t)^2 * (1 - variation (row p x t) q) ≤
      4 * Fintype.card I := by
  let u := (Fintype.card I : ℝ) * (1-1/B)^t
  let a := row p x t
  obtain ⟨hp, _, v⟩ := moments p h B rules x start t
  have bound (y : V) :
      u^2*(a y+q y-|a y-q y|) ≤
      4*(a y*(totalSign h y-u)^2 + q y*(totalSign h y)^2) := by
    rcases le_total (a y) (q y) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith only [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (totalSign h y)),
        mul_nonneg (show 0 ≤ a y from hp.1 y) (sq_nonneg (2*totalSign h y-u))]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (totalSign h y-u)),
        mul_nonneg (hq.1 y) (sq_nonneg (2*totalSign h y-u))]
  have k := sum_le_sum (s := univ) (fun y _ => bound y)
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    show ∑ y, a y = 1 from hp.2,hq.2] at k
  change u^2 * (1-variation a q) ≤ _
  change moment a (fun y => (totalSign h y-u)^2) ≤ _ at v
  unfold moment at variance v
  unfold variation
  linarith

end Reversal
