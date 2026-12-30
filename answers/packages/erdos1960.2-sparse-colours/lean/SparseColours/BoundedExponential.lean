module

public import SparseColours.Hitting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Shift

open Real (exp)

variable {A : Type} [Fintype A] [Nonempty A]

omit [Nonempty A] in
lemma mean_abs (f : A → ℝ) : |avg f| ≤ avg (fun a => |f a|) := by
  rw [abs_le]
  constructor
  · have h := avg_le (f:=fun a => -|f a|) (g:=f) fun a => neg_abs_le _
    simpa [avg] using h
  · exact avg_le fun a => le_abs_self _

private lemma small_exp {x : ℝ} (hx : x ≤ 1/2) : exp x ≤ 1 + x + 2*x^2 := by
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, le_inv_comm₀] at he
  · exact he.trans (by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < -x + 1)]
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)])
  · linarith
  · positivity

private lemma one_draw {g : A → ℝ} (h : ∀ i j, |g i - g j| ≤ 3)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/6) :
    avg (fun i => exp (s*(avg g-g i))) ≤ exp (18*s^2) := by
  have h1 (i : A) : |avg g - g i| ≤ 3 := by
    have h' := (mean_abs (fun j => g j - g i)).trans
      (avg_le (g:=fun _ => 3) (fun j => h j i))
    simpa only [avg_sub,avg_const] using h'
  have h2 (i : A) : exp (s*(avg g-g i)) ≤ 1 + s*(avg g-g i) + 18*s^2 := by
    have h3 := (abs_le.mp (h1 i)).2
    have h4 := sq_le_sq.mpr ((h1 i).trans (le_abs_self _))
    refine (small_exp (show s*(avg g-g i) ≤ 1/2 by nlinarith)).trans ?_
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg s)]
  apply (avg_le h2).trans
  rw [avg_add,avg_add,mul_avg,avg_sub,avg_const,avg_const,avg_const]
  simpa [add_comm] using Real.add_one_le_exp (18*s^2)

/-- Changing one coordinate of the independent word changes the observable by at most three. -/
def smallChanges {M : ℕ} (f : (Fin M → A) → ℝ) : Prop :=
  ∀ (u v : Fin M → A) (i : Fin M), (∀ j, j ≠ i → u j = v j) → |f u - f v| ≤ 3

lemma lower_exp {M : ℕ} {f : (Fin M → A) → ℝ} (hf : smallChanges f)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/6) :
    avg (fun u => exp (s*(avg f - f u))) ≤ exp (18*M*s^2) := by
  induction M with
  | zero =>
    have h : f = fun _ => f (fun i => Fin.elim0 i) :=
      funext fun u => congrArg f (Subsingleton.elim _ _)
    rw [h]
    simp
  | succ M ih =>
    let u := fun (a : A) (w : Fin M → A) =>
      (Fin.consEquiv (fun _ : Fin (M+1) => A)) (a,w)
    let g := fun (a : A) (w : Fin M → A) => f (u a w)
    have h1 (a : A) : smallChanges (g a) := by
      intro v w i hv
      apply hf _ _ i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [u,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_succ]
        exact hv j (fun he => hj (congrArg Fin.succ he))
    have h2 (a b : A) : |avg (g a)-avg (g b)| ≤ 3 := by
      rw [← avg_sub]
      refine (mean_abs _).trans ?_
      have h3 (w : Fin M → A) : |g a w - g b w| ≤ 3 := by
        apply hf _ _ 0
        intro j hj
        cases j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ j =>
          simp [u,Fin.consEquiv]
      simpa only [avg_const] using (avg_le (g:=fun _ => 3) h3)
    have h4 (a : A) : avg (fun w => exp (s*(avg f - g a w))) ≤
        exp (s*(avg f - avg (g a))) * exp (18*M*s^2) := by
      have h5 (w : Fin M → A) : s*(avg f - g a w) =
          s*(avg f - avg (g a)) + s*(avg (g a) - g a w) := by ring
      simp only [h5,Real.exp_add,mul_avg]
      exact mul_le_mul_of_nonneg_left (ih (h1 a)) (Real.exp_pos _).le
    rw [avg_prepend]
    refine (avg_le h4).trans ?_
    have hv : avg f = avg fun a => avg (g a) := avg_prepend f
    rw [avg_mul,hv]
    apply (mul_le_mul_of_nonneg_right (one_draw h2 hs ht) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Nat.cast_succ]
    exact le_of_eq (congrArg exp (by ring))

/-- A linear gap below the mean has exponentially small probability. -/
lemma lower_deviation {M n b : ℕ} {f : (Fin M → A) → ℝ} (hf : smallChanges f)
    {s a G : ℝ} (hs : 0 < s) (ht : s ≤ 1/6) (hc : 72*G*s ≤ a)
    (hm : (M:ℝ) ≤ G*n) (hmn : a*n ≤ avg f) (hb : (b:ℝ) ≤ a*n/2) :
    avg (fun u => if f u < b then (1:ℝ) else 0) ≤ exp (-(s*a/4)*n) := by
  have h (u : Fin M → A) : (if f u < b then (1:ℝ) else 0) ≤
      exp (-(s*a*n/2)) * exp (s*(avg f - f u)) := by
    rw [← Real.exp_add]
    split
    · rename_i h
      apply Real.one_le_exp_iff.mpr
      nlinarith only [mul_nonneg hs.le (show 0 ≤ avg f - f u - a*n/2 by linarith only [h,hb,hmn])]
    · exact (Real.exp_pos _).le
  refine (avg_le h).trans ?_
  rw [mul_avg]
  refine (mul_le_mul_of_nonneg_left (lower_exp hf hs.le ht) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg s),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ s*n by positivity)]


end SparseColours.Shift
