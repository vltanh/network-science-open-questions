module

public import DimerLimit.Activity
public import DimerLimit.Transfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}

noncomputable def activity (y : Finset V → ℝ) (e : Finset V) := exp (y e)

noncomputable def total (F : Finset (Edges V)) (y : Finset V → ℝ) :=
  ∑ M ∈ F, mass (activity y) M

noncomputable def pressure (G : Edges V) (y : Finset V → ℝ) :=
  log (total (ensemble G) y)

noncomputable def prodSum (G : Edges V) (x y : Finset V → ℝ) :=
  ∑ e ∈ G, x e * y e

noncomputable def cost (G : Edges V) (x y : Finset V → ℝ) :=
  pressure G y - prodSum G x y

noncomputable def law (F : Finset (Edges V)) (y : Finset V → ℝ) (M : Edges V) :=
  mass (activity y) M / total F y

noncomputable def profile (F : Finset (Edges V)) (y : Finset V → ℝ) (e : Finset V) : ℝ := by
  classical
  exact ∑ M ∈ F, if e ∈ M then law F y M else 0

def Box (G : Edges V) (y : Finset V → ℝ) (L : ℝ) := ∀ e ∈ G, |y e| ≤ L

theorem exists_match (G : Edges V) : (ensemble G).Nonempty :=
  ⟨∅,by simp [Matching]⟩

theorem activity_nonneg (G : Edges V) (y : Finset V → ℝ) : ∀ e ∈ G, 0 ≤ activity y e :=
  fun _ _ => (exp_pos _).le

theorem mass_exp (y : Finset V → ℝ) (M : Edges V) :
    mass (activity y) M = exp (∑ e ∈ M, y e) := (exp_sum M y).symm

theorem total_pos (n : F.Nonempty) (y : Finset V → ℝ) : 0 < total F y :=
  sum_pos (fun M _ => (mass_exp y M).symm ▸ exp_pos _) n

theorem law_nonneg (n : F.Nonempty) (y : Finset V → ℝ) (M : Edges V) : 0 ≤ law F y M :=
  div_nonneg (by rw [mass_exp]; exact (exp_pos _).le) (total_pos n y).le

theorem law_sum (n : F.Nonempty) (y : Finset V → ℝ) : ∑ M ∈ F, law F y M = 1 := by
  unfold law
  rw [← sum_div]
  exact div_self (total_pos n y).ne'

theorem profile_eq (G : Edges V) (y : Finset V → ℝ) :
    profile (ensemble G) y = marginal G (activity y) := by
  classical
  funext e
  simp only [profile,← sum_filter,law,← sum_div,total,marginal,prob,event,part]
  congr 3

theorem average (sub : F ⊆ ensemble G) (y z : Finset V → ℝ) :
    prodSum G (profile F y) z = ∑ M ∈ F, law F y M * (∑ e ∈ M, z e) := by
  classical
  simp only [prodSum,profile,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro M hm
  simp only [ite_mul,zero_mul,mul_sum,← sum_filter]
  rw [show G.filter (· ∈ M) = M by
    ext e
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun t => (mem_ensemble.mp (sub hm)).1 t]

theorem profile_majorized {I : Type*} (c : Finset V → I) (sub : F ⊆ ensemble G)
    (n : F.Nonempty) (y : Finset V → ℝ) : majorized G c (profile F y) := by
  intro p
  let f (e : Finset V) := price p (c e)
  obtain ⟨M,h,m⟩ := exists_max_image F (fun M => ∑ e ∈ M, f e) n
  refine ⟨M,sub h,?_⟩
  calc
    _ = prodSum G (profile F y) f := sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := average sub y f
    _ ≤ ∑ N ∈ F, law F y N * (∑ e ∈ M, f e) :=
      sum_le_sum fun N hN => mul_le_mul_of_nonneg_left (m N hN) (law_nonneg n y N)
    _ = _ := by rw [← sum_mul,law_sum n,one_mul]

theorem size_average (sub : F ⊆ ensemble G) (y : Finset V → ℝ) :
    (∑ e ∈ G, profile F y e) = ∑ M ∈ F, law F y M * (#M : ℝ) := by
  simpa [prodSum] using average sub y (fun _ => 1)

theorem log_law (n : F.Nonempty) (y : Finset V → ℝ) (M : Edges V) :
    law F y M = exp ((∑ e ∈ M, y e) - log (total F y)) := by
  rw [exp_sub, exp_log (total_pos n _), law, mass_exp]

theorem compare_law (n : F.Nonempty) (nf : H.Nonempty) (y z : Finset V → ℝ) (M : Edges V) :
    law F y M * (((∑ e ∈ M, z e) - log (total H z)) -
      ((∑ e ∈ M, y e) - log (total F y)) + 1) ≤ law H z M := by
  rw [log_law n,log_law nf]
  exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
    (by rw [← exp_add, add_sub_cancel])

theorem supporting (sub : F ⊆ ensemble G) (n : F.Nonempty) (y z : Finset V → ℝ) :
    log (total F y) - prodSum G (profile F y) y ≤ cost G (profile F y) z := by
  have h := sum_le_sum (s := F) (fun M _ => compare_law n (exists_match G) y z M)
  have r := h.trans (sum_le_sum_of_subset_of_nonneg sub
    (fun M _ _ => law_nonneg (exists_match G) z M))
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,law_sum n,law_sum (exists_match _),one_mul] at r
  rw [cost,pressure,average sub,average sub]
  linarith

theorem dual_min (G : Edges V) (y z : Finset V → ℝ) :
    cost G (profile (ensemble G) y) y ≤ cost G (profile (ensemble G) y) z :=
  supporting (Subset.refl _) (exists_match G) y z

end DimerLimit
