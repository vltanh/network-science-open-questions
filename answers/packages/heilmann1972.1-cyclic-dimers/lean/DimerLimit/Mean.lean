module

public import DimerLimit.Basic

@[expose] public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

noncomputable def mean (G : Edges V) (b : Finset V → ℝ) (f : Edges V → ℝ) :=
  (∑ M ∈ ensemble G, f M * mass b M) / part G b

noncomputable def count (S : Finset V) (P : V → Edges V → Prop) (M : Edges V) : Finset V :=
  by classical exact S.filter fun u => P u M

section
omit [DecidableEq V]

@[simp] theorem mem_count {P : V → Edges V → Prop} :
    u ∈ count S P M ↔ u ∈ S ∧ P u M := by
  simp [count]

theorem mean_mono (hb : ∀ e ∈ G, 0 ≤ b e) {f g : Edges V → ℝ}
    (le : ∀ M ∈ ensemble G, f M ≤ g M) : mean G b f ≤ mean G b g :=
  div_le_div_of_nonneg_right (sum_le_sum fun M h =>
    mul_le_mul_of_nonneg_right (le M h) (mass_nonneg hb (mem_ensemble.mp h).1))
    (part_pos hb).le

theorem mean_const (hb : ∀ e ∈ G, 0 ≤ b e) (a : ℝ) : mean G b (fun _ => a) = a := by
  rw [mean,← mul_sum]
  exact mul_div_cancel_right₀ a (part_pos hb).ne'

theorem mean_add (f g : Edges V → ℝ) :
    mean G b (fun M => f M + g M) = mean G b f + mean G b g := by
  simp only [mean,add_mul,sum_add_distrib,add_div]

theorem mean_mul (a : ℝ) (f : Edges V → ℝ) :
    mean G b (fun M => a * f M) = a * mean G b f := by
  simp only [mean,mul_assoc,← mul_sum,mul_div_assoc]

theorem mean_indicator (G : Edges V) (b : Finset V → ℝ) (P : Edges V → Prop)
    [DecidablePred P] : mean G b (fun M => if P M then 1 else 0) = prob G b P := by
  classical
  simp [mean, prob, event, sum_filter]
  refine congrArg (· / part G b) (sum_congr rfl ?_)
  intro M _
  by_cases h : P M <;> simp [h]

theorem mean_card {A : Type*} (T : Finset A) (P : A → Edges V → Prop)
    (D : Edges V → Finset A) (m : ∀ M ∈ ensemble G, ∀ i, i ∈ D M ↔ i ∈ T ∧ P i M) :
    mean G b (fun M => (#(D M) : ℝ)) = ∑ i ∈ T, prob G b (P i) := by
  classical
  have eq (M) (h : M ∈ ensemble G) : D M = T.filter (fun i => P i M) := by
    ext i
    rw [m M h,mem_filter]
  simp only [mean,prob,event,sum_filter,← sum_div]
  rw [sum_comm (s := T)]
  refine congrArg (· / part G b) (sum_congr rfl ?_)
  intro M hm
  rw [eq _ hm,← sum_boole,sum_mul]
  simp [ite_mul]

end

theorem mean_inside :
    mean G b (fun M => (#(inside M S) : ℝ)) = ∑ e ∈ inside G S, marginal G b e := by
  refine mean_card (inside G S) (fun e M => e ∈ M) _ ?_
  intro M hm e
  simp only [mem_inside]
  exact ⟨fun h => ⟨⟨(mem_ensemble.mp hm).1 h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem odd_excess (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (odd : #S % 2 = 1)
    (D : Finset (Edges V)) (sub : D ⊆ ensemble G)
    (gap : ∀ M ∈ D, 2 * #(inside M S) + 3 ≤ #S) :
    (∑ M ∈ D, mass b M) / part G b + (∑ e ∈ inside G S, marginal G b e) ≤
      ((#S : ℝ) - 1) / 2 := by
  let P (M : Edges V) := M ∈ D
  have ev : D = event G P := by
    ext M
    rw [mem_event]
    exact ⟨fun h => ⟨mem_ensemble.mp (sub h),h⟩,fun h => h.2⟩
  rw [ev,← mean_inside]
  change prob G b (fun M => M ∈ D) + _ ≤ _
  rw [← mean_indicator,← mean_add]
  apply le_trans _ (mean_const hb _).le
  refine mean_mono hb ?_
  intro M hm
  obtain ⟨a,c⟩ := mem_ensemble.mp hm
  have le := card_le_card (covered_inside (M := M) (S := S))
  rw [twice_inside c (g.subset a)] at le
  split
  · rename_i d
    have h := gap M d
    have r : 2 * (#(inside M S) : ℝ) + 3 ≤ #S := by exact_mod_cast h
    linarith
  · have h : 2 * #(inside M S) + 1 ≤ #S := by omega
    have r : 2 * (#(inside M S) : ℝ) + 1 ≤ #S := by exact_mod_cast h
    linarith

end DimerLimit
