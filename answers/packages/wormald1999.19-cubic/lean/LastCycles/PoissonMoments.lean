module

public import LastCycles.MixedLimit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

lemma run_abs (d i : ℕ) (G : Graph V) (P : Graph V → ℝ) :
    |run d P i G| ≤ run d (fun J => |P J|) i G := by
  induction i generalizing G with
  | zero => exact le_rfl
  | succ i ih =>
    rw [run,run]
    split
    · rw [abs_div,Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ih _)
    exact ih G

lemma run_sub (d i : ℕ) (G : Graph V) (P Q : Graph V → ℝ) :
    run d (fun J => P J-Q J) i G = run d P i G - run d Q i G := by
  induction i generalizing G with
  | zero => rfl
  | succ i ih =>
    rw [run,run,run]
    split <;> simp only [ih,sum_sub_distrib,sub_div]

def regularPart (d n : ℕ) (L : List ℕ) :=
  run d (fun G : Graph (Fin n) => factorialProduct G L * indicator (regular d) G)
    (d*n/2) emptyGraph

lemma regular_error (d n : ℕ) (L : List ℕ) {K : ℝ} (hK : 0 < K) :
    |mixed d n L - regularPart d n L| ≤
      (2*K^L.length)*(1-finish n d) + 2/K * sizeMoment d n (L.length+1) L := by
  have hp (G : Graph (Fin n)) :
      |factorialProduct G L - factorialProduct G L * indicator (regular d) G| ≤
        2*K^L.length * (1-indicator (regular d) G) + 2/K * totalSize G L ^ (L.length+1) := by
    have hh := total_pos G L
    by_cases h : regular d G
    · rw [indicator,ite_eq_left h,mul_one,sub_self,sub_self,mul_zero,zero_add,abs_zero]
      positivity
    rw [indicator,ite_eq_right h,mul_zero,sub_zero,sub_zero,mul_one]
    have ht := (factorial_abs G L).trans (trunc_high hK hh.le L.length)
    rw [div_eq_mul_inv,mul_assoc]
    linarith [pow_nonneg hK.le L.length,
      mul_nonneg (inv_pos.mpr hK).le (pow_nonneg hh.le (L.length+1))]
  rw [mixed,regularPart,← run_sub]
  refine (run_abs _ _ _ _).trans ((run_mono hp _ _ _).trans ?_)
  rw [run_plus,run_scale,run_sub,run_const,run_scale,finish,process,Fintype.card_fin]
  exact le_rfl

lemma regular_limit (hd : 2 ≤ d) (hl : validList L) :
    Tendsto (fun n => mixedRegular d n L) (evenOrders d) (𝓝 (L.map (intensity d)).prod) := by
  obtain ⟨C,hC,hb⟩ := total_bound hd hl (L.length+1)
  have hg := (finishLaw d hd).const_sub 1
  rw [sub_self] at hg
  have he := scaled_error (f:=fun n => mixed d n L - regularPart d n L)
    L.length hC hg (fun K hK n => (regular_error d n L hK).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb n) (by positivity))))
  have hu := ((mixed_limit hd hl).mono_left (evenOrders_le d)).sub he
  simp only [sub_sub_cancel,sub_zero] at hu
  have hh := hu.div (finishLaw d hd) one_ne_zero
  rw [div_one] at hh
  exact hh

/-- Positive means and all mixed factorial moments, with and without regularity conditioning. See `thm:mixed`. -/
theorem poissonMoments (d : ℕ) (hd : 2 ≤ d) :
    ∃ μ : ℕ → ℝ,
      (∀ l : ℕ, 3 ≤ l → 0 < μ l ∧ ∀ R : Profile (Fin l), flow d R →
        Filter.Tendsto (cycleRate l R) Filter.atTop (nhds (μ l))) ∧
      (∀ L : List ℕ, (∀ l ∈ L, 3 ≤ l) →
        Filter.Tendsto (fun n => mixed d n L) Filter.atTop (nhds (L.map μ).prod) ∧
        Filter.Tendsto (fun n => mixedRegular d n L) (evenOrders d) (nhds (L.map μ).prod)) := by
  exact ⟨intensity d,fun _ h => ⟨intensity_pos hd h,intensity_limit hd h⟩,
    fun _ h => ⟨mixed_limit hd h,regular_limit hd h⟩⟩

end LastCycles
