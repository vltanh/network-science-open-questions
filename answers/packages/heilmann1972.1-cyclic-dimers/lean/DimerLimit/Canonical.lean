module

public import DimerLimit.Tilt

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a k : ℕ} {I : Type*} {c : Finset V → I} {B K r μ : ℝ} {j : ℕ}
open Filter Topology

noncomputable def sized (G : Edges V) (j : ℕ) := (ensemble G).filter fun M => #M = j

def Saturated (G : Edges V) (j : ℕ) :=
  (sized G j).Nonempty ∧ ∀ M ∈ ensemble G, #M ≤ j

noncomputable def canonical (G : Edges V) (b : Finset V → ℝ) (j : ℕ) :=
  log (total (sized G j) b)

theorem sized_sub : sized G j ⊆ ensemble G := filter_subset _ _

theorem size_eq (n : (sized G j).Nonempty) (b : Finset V → ℝ) :
    weightSum G (profile (sized G j) b) = j := by
  rw [weightSum,size_average sized_sub]
  calc
    _ = ∑ M ∈ sized G j, law (sized G j) b M * j :=
      sum_congr rfl fun M hm => by rw [(mem_filter.mp hm).2]
    _ = _ := by rw [← sum_mul,law_sum n,one_mul]

theorem size_le (t : Saturated G j) (z : Finset V → ℝ) :
    weightSum G (profile (ensemble G) z) ≤ j := by
  rw [weightSum,size_average (Subset.refl _)]
  calc
    _ ≤ ∑ M ∈ ensemble G, law (ensemble G) z M * j := by
      refine sum_le_sum fun M hm => ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.2 _ hm)
        (law_nonneg (exists_match _) _ _)
    _ = _ := by rw [← sum_mul,law_sum (exists_match _),one_mul]

theorem grand_lower (n : (sized G j).Nonempty) (b : Finset V → ℝ) (μ : ℝ) :
    canonical G b j ≤ loss G b j μ := by
  have h := supporting sized_sub n b (tilt b μ)
  have p := cost_tilt G (profile (sized G j) b) b μ
  rw [size_eq n] at p
  rw [canonical]
  linarith

theorem centered_sum (G : Edges V) (b : Finset V → ℝ) (j : ℕ) (μ : ℝ) :
    loss G b j μ =
      log (∑ M ∈ ensemble G, mass (activity b) M * exp (((#M:ℝ) - j)*μ)) := by
  have eq : ∑ M ∈ ensemble G, mass (activity b) M * exp (((#M:ℝ) - j)*μ) =
      total (ensemble G) (tilt b μ) * exp (-(j*μ)) := by
    rw [total,sum_mul]
    refine sum_congr rfl fun M _ => ?_
    rw [mass_exp,mass_exp,← exp_add,← exp_add]
    simp only [tilt,sum_add_distrib,sum_const,nsmul_eq_mul]
    ring_nf
  rw [eq,log_mul (total_pos (exists_match _) _).ne' (exp_pos _).ne',log_exp]
  rfl

theorem zero_temperature (h : Saturated G j) (b : Finset V → ℝ) :
    Tendsto (loss G b j) atTop (𝓝 (canonical G b j)) := by
  have far (M : Edges V) (hm : M ∈ ensemble G) :
      Tendsto (fun μ : ℝ => mass (activity b) M * exp (((#M:ℝ) - j)*μ)) atTop
        (𝓝 (if #M = j then mass (activity b) M else 0)) := by
    by_cases eq : #M = j
    · simp only [eq,sub_self,zero_mul,exp_zero,mul_one,ite_true]
      exact tendsto_const_nhds
    have r : (#M:ℝ) - j < 0 :=
      sub_neg.mpr (by exact_mod_cast lt_of_le_of_ne (h.2 _ hm) eq)
    have s := tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg r
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id))
    simpa [eq,Function.comp_def] using s.const_mul (mass (activity b) M)
  have sum := tendsto_finsetSum (ensemble G) far
  rw [← sum_filter] at sum
  have prop := sum.log (total_pos h.1 b).ne'
  simpa only [funext (centered_sum G b j),canonical,total,sized] using prop

end DimerLimit
