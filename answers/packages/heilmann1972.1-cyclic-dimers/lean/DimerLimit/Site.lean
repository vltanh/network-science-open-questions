module

public import DimerLimit.Coupling

@[expose] public section

open Finset

namespace DimerLimit

open Real Filter Topology

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : Edges V} {H : Edges W} {b : Finset V → ℝ} {c : Finset W → ℝ}
    {v : V} {w : W} {a r : ℕ} {B T μ δ ε : ℝ}

noncomputable def slopeAt (G : Edges V) (b : Finset V → ℝ) (μ : ℝ) :=
  (1 - avgSite (monoAt G b μ)) / 2

variable [Nonempty V] [Nonempty W]

theorem slope_eq (g : Pairs G) (b : Finset V → ℝ) (μ : ℝ) :
    slopeAt G b μ = prodSum G (profile (ensemble G) (tilt b μ)) (fun _ => 1) /
      sizeOfGraph V := by
  have u := size_positive V
  have eq (x : Finset V → ℝ) : (∑ v, ∑ e ∈ incident G v, x e) = 2 * ∑ e ∈ G, x e := by
    rw [incidence_sum,mul_sum]
    exact sum_congr rfl fun e he => by simp [g e he]
  simp only [slopeAt,avgSite,monoAt,vacancy_eq,slack,prodSum,mul_one,sum_sub_distrib,
    sum_const,nsmul_eq_mul,card_univ,eq]
  rw [show (Fintype.card V : ℝ) = sizeOfGraph V from rfl]
  field_simp
  ring

theorem site_deriv (g : Pairs G) (b : Finset V → ℝ) (μ : ℝ) :
    HasDerivAt (perSite G b) (slopeAt G b μ) μ := by
  rw [slope_eq g]
  have a := (hasDerivAt_id' μ).sub_const μ
  have z := press_deriv G (tilt b μ) (fun _ => 1)
  rw [← sub_self μ] at z
  have r := (z.scomp (h := fun t => t - μ) μ a).div_const (sizeOfGraph V)
  unfold perSite grand
  simpa only [perSite,grand,Function.comp_def,tilt,mul_one,one_smul,add_assoc,
    add_sub_cancel] using! r

theorem slope_diff (g : Pairs G) (d : Degree G a) (h : Box G b B)
    (g' : Pairs H) (d' : Degree H a) (h' : Box H c B) (t : μ ≤ T)
    (p : Coupled G b H c r δ) (u : decay (loadMax a B T) r ≤ δ) :
    ‖slopeAt G b μ - slopeAt H c μ‖ ≤ δ := by
  obtain ⟨lo,hi⟩ := abs_le.mp (mono_diff g d h g' d' h' t p)
  rw [Real.norm_eq_abs,abs_le,slopeAt,slopeAt]
  constructor <;> linarith

theorem site_small (g : Pairs G) (d : Degree G a) (h : Box G b B) (μ : ℝ) :
    0 ≤ perSite G b μ ∧ perSite G b μ ≤ loadMax a B μ := by
  have bit : 1 ≤ total (ensemble G) (tilt b μ) := by
    apply le_trans _ (single_le_sum (f := mass (activity (tilt b μ)))
      (fun M hm => mass_nonneg (activity_nonneg G _) (mem_ensemble.mp hm).1)
      (show ∅ ∈ ensemble G by simp [Matching]))
    simp [mass]
  have m : total (ensemble G) (tilt b μ) ≤ exp (∑ _ ∈ G, exp (B+μ)) := by
    rw [exp_sum]
    calc
      _ ≤ ∑ M ∈ G.powerset, mass (activity (tilt b μ)) M := by
        exact sum_le_sum_of_subset_of_nonneg (fun _ hh => mem_powerset.mpr (mem_ensemble.mp hh).1)
          (fun M hm _ => mass_nonneg (activity_nonneg G _) (mem_powerset.mp hm))
      _ = ∏ e ∈ G, (1 + activity (tilt b μ) e) := (prod_one_add G).symm
      _ ≤ _ := by
        refine prod_le_prod₀ (fun e _ => ?_) (fun e he => ?_)
        · unfold activity
          positivity
        · rw [add_comm]
          exact (add_one_le_exp _).trans (exp_le_exp.mpr
            (exp_le_exp.mpr (add_le_add_left (le_trans (le_abs_self _) (h _ he)) _)))
  rw [perSite,grand,pressure]
  refine ⟨div_nonneg (log_nonneg bit) (size_positive V).le,?_⟩
  rw [div_le_iff₀ (size_positive _)]
  have f := log_le_log (by linarith) m
  rw [log_exp,sum_const,nsmul_eq_mul] at f
  refine f.trans ?_
  unfold loadMax
  rw [mul_comm _ (sizeOfGraph V),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_degree g d) (exp_pos _).le

end DimerLimit
