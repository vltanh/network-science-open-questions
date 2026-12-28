module

public import ShuffleCriterion.Defs

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

namespace ShuffleCriterion

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
lemma energy_nonneg (f : G → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_step (P : Law G) (f : G → ℝ) : ∑ x, step P f x = ∑ x, f x := by
  unfold step
  rw [sum_comm]
  calc
    _ = ∑ g, P.p g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum]
      exact congrArg (P.p g * ·) (Equiv.sum_comp (Equiv.mulRight g⁻¹) f)
    _ = _ := by rw [← sum_mul, P.total, one_mul]

lemma mass_run (P : Law G) (f : G → ℝ) (t : ℕ) : ∑ x, run P f t x = ∑ x, f x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, mass_step, ih]

lemma moment (P : Law G) (f h : G → ℝ) :
    (∑ g, P.p g * ∑ x, (f (x * g⁻¹) - h x) ^ 2) =
      energy f + energy h - 2 * ∑ x, step P f x * h x := by
  have h1 (g : G) : ∑ x, f (x * g⁻¹) ^ 2 = energy f :=
    Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun x => f x ^ 2)
  have h2 : (∑ g, P.p g * ∑ x, 2 * f (x * g⁻¹) * h x) = 2 * ∑ x, step P f x * h x := by
    simp only [step, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
    ring
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, h1, mul_add, mul_sub]
  rw [h2, ← sum_mul, ← sum_mul, P.total]
  unfold energy
  ring

/-- One step loses precisely its weighted squared error. See `lem:variance`. -/
theorem variance {G : Type} [Group G] [Fintype G] (P : Law G) (f : G → ℝ) :
    (∑ g, P.p g * ∑ x, (f (x * g⁻¹) - step P f x) ^ 2) =
      energy f - energy (step P f) := by
  rw [moment]
  simp only [← sq, energy]
  ring

lemma decay (P : Law G) (f : G → ℝ) : Antitone fun t => energy (run P f t) := by
  refine antitone_nat_of_succ_le fun t => ?_
  rw [run, ← sub_nonneg, ← variance]
  exact sum_nonneg fun g _ => mul_nonneg (P.pos g) (sum_nonneg fun _ _ => sq_nonneg _)

lemma track_cast (P : Law G) (f : G → ℝ) {T : ℕ} (i : Fin T) :
    track P f T i.castSucc = run P f i.val := by
  simp [track, i.isLt.ne]

lemma track_last (P : Law G) (f : G → ℝ) (T : ℕ) :
    track P f T (Fin.last T) = 0 := by simp [track]

lemma track_zero (P : Law G) (f : G → ℝ) {T : ℕ} (hT : 0 < T) :
    track P f T 0 = f := by simp [track, hT.ne, run]

private lemma one_step {T : ℕ} (i : Fin T) : i.castSucc + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by simp)]
  rfl

private lemma inner (P : Law G) (f : G → ℝ) {T : ℕ} (i : Fin T) :
    (∑ g, P.p g * ∑ x, (track P f T i.castSucc (x * g⁻¹) -
        track P f T i.succ x) ^ 2) =
      energy (track P f T i.castSucc) - energy (track P f T i.succ) := by
  rw [track_cast]
  by_cases h : i.val + 1 = T
  · rw [show i.succ = Fin.last T from Fin.ext h, track_last, moment]
    simp [energy]
  · have he : track P f T i.succ = step P (run P f i.val) := by
      simp [track, h, run]
    rw [he, variance]

omit [Group G] in
lemma weighted_swap {I : Type} [Fintype I] (P : Law G) (a : G → I → ℝ) :
    ∑ g, P.p g * ∑ i, a g i = ∑ i, ∑ g, P.p g * a g i := by
  simp only [mul_sum]
  rw [sum_comm]

/-- A zero slice closes the trajectory with total expected cost twice the initial energy. See `lem:cylinder`. -/
theorem cylinder {G : Type} [Group G] [Fintype G] (P : Law G) (f : G → ℝ)
    (T : ℕ) (hT : 0 < T) :
    (∑ g, P.p g * cost (track P f T) g 1) = 2 * energy f := by
  let F := track P f T
  have hs : ∑ i : Fin T, (energy (F i.castSucc) - energy (F i.succ)) = energy f := by
    have hh := (Fin.sum_univ_castSucc (fun i : Fin (T + 1) => energy (F i))).symm.trans
      (Fin.sum_univ_succ _)
    rw [sum_sub_distrib]
    simp only [F, track_zero P f hT, track_last, show energy (0 : G → ℝ) = 0 by simp [energy]]
      at hh ⊢
    linarith
  simp only [cost, Int.cast_one]
  rw [weighted_swap, Fin.sum_univ_castSucc]
  simp only [one_step, Fin.last_add_one, track_last, track_zero P f hT]
  simp_rw [inner]
  rw [hs, moment]
  simp [energy, step]
  ring

end ShuffleCriterion
