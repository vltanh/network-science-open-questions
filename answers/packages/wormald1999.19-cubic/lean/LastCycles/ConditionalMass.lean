module

public import LastCycles.PointMass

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

variable {a : Fin r ↪ ℕ} {z : Fin r → ℕ} {m k j : ℕ} {T : Finset (Fin r)}

def massPart (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) :=
  run d (fun G : Graph (Fin n) => indicator (countEvent a z) G * indicator (regular d) G)
    (d*n/2) emptyGraph

lemma mass_lower (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) :
    0 ≤ massPart d n a z := by
  apply run_nonneg
  intro G
  unfold indicator
  split <;> split <;> norm_num

lemma mass_upper (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) :
    massPart d n a z ≤ countMass d n a z := by
  apply run_mono
  intro G
  unfold indicator
  split <;> split <;> norm_num

lemma mass_error (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) :
    countMass d n a z - (1-finish n d) ≤ massPart d n a z := by
  have h (G : Graph (Fin n)) :
      indicator (countEvent a z) G - (1 - indicator (regular d) G) ≤
      indicator (countEvent a z) G * indicator (regular d) G := by
    unfold indicator
    split <;> split <;> norm_num
  have hh := run_mono h d (d*n/2) emptyGraph
  rw [run_sub,run_sub,run_const] at hh
  unfold massPart countMass finish process
  rw [Fintype.card_fin]
  exact hh

lemma reg_mass_bound (h : 1/2 ≤ finish n d) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) :
    0 ≤ countMassRegular d n a z ∧ countMassRegular d n a z ≤ 2 * countMass d n a z := by
  have hx : 0 < finish n d := by linarith
  refine ⟨div_nonneg (mass_lower _ _ _ _) hx.le, (div_le_iff₀ hx).mpr ?_⟩
  change massPart d n a z ≤ _
  have hh := mass_upper d n a z
  nlinarith [mul_nonneg (le_trans (mass_lower _ _ _ _) hh) (sub_nonneg.mpr h)]

lemma regular_count_limit (hd : 2 ≤ d) (ha : ∀ i, 3 ≤ a i) (z : Fin r → ℕ) :
    Tendsto (fun n => countMassRegular d n a z) (evenOrders d)
      (𝓝 (independent (intensity d) a z)) := by
  have hy := (count_limit hd ha z).mono_left (evenOrders_le d)
  have hl := hy.sub ((finishLaw d hd).const_sub 1)
  rw [sub_self,sub_zero] at hl
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f:=fun n => massPart d n a z) hl hy (fun n => mass_error d n a z)
      (fun n => mass_upper d n a z)
  have hx := hh.div (finishLaw d hd) one_ne_zero
  rw [div_one] at hx
  exact hx

end LastCycles
