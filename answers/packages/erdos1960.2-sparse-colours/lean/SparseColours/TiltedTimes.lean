module

public import SparseColours.Triangle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable (q : ℕ) [NeZero q] (r : ℕ) {t : ℝ}
open Real (exp)

def timeWeight (t : ℝ) (x : Graph V) := exp (t * x.card)

def hitMoment (t : ℝ) (L : ℕ) (x : Graph V) :=
  avg fun ω : Fin L → Pair V => exp (t * total (feasible q r) x ω)

lemma time_inc (ht : 0 ≤ t) : Monotone (timeWeight (V := V) t) :=
  fun _ _ h => Real.exp_monotone (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Multiset.card_le_card h)) ht)

@[simp] lemma time_empty (t : ℝ) : timeWeight (V := V) t 0 = 1 := by simp [timeWeight]

lemma time_step (t : ℝ) (e : Pair V) (x : Graph V) :
    timeWeight t (e ::ₘ x) = timeWeight t x * exp t := by
  simp [timeWeight,mul_add,Real.exp_add]

lemma hitMoment_step (t : ℝ) (L : ℕ) (x : Graph V) :
    hitMoment q r t (L+1) x =
      exp (t * feasible q r x) * avg fun e => hitMoment q r t L (e ::ₘ x) := by
  unfold hitMoment
  rw [avg_prepend]
  simp only [total_prepend,mul_add,Real.exp_add,mul_avg]

lemma no_gain {W : Graph V → ℝ} (L : ℕ) {x : Graph V} (hx : ¬ opt q x ≤ r) :
    forward (fun y => avg (gain q r W y)) L x = 0 := by
  induction L generalizing x with
  | zero => simp [forward]
  | succ L ih =>
    have h (e : Pair V) : ¬ opt q (e ::ₘ x) ≤ r :=
      fun he => hx ((opt_mono q (Multiset.le_cons_self x e)).trans he)
    have h' (e : Pair V) : gain q r W x e = 0 := by simp [gain,h e]
    rw [forward_step]
    simp only [fun e => ih (h e)]
    simp [h',avg]

lemma moment_one (hn : 2 ≤ Fintype.card V) (ht : 0 ≤ t) (L : ℕ) (x : Graph V) :
    1 ≤ hitMoment q r t L x := by
  let _ := pair_nonempty hn
  have h (ω : Fin L → Pair V) :
      1 ≤ exp (t * total (feasible q r) x ω) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ht
      (sum_nonneg fun _ _ => feasible_nonneg _ _ _))
  simpa only [avg_const,hitMoment] using avg_le h

lemma successful_gain (hn : 2 ≤ Fintype.card V) (ht : 0 ≤ t) (L : ℕ) (x : Graph V) :
    timeWeight t x + forward (fun y => avg (gain q r (timeWeight t) y)) L x ≤
      timeWeight t x * hitMoment q r t L x := by
  let _ := pair_nonempty hn
  induction L generalizing x with
  | zero =>
    simp only [forward,Finset.sum_range_zero,add_zero]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (moment_one q r hn ht 0 x)
  | succ L ih =>
    by_cases hx : opt q x ≤ r
    case neg =>
      rw [no_gain q r _ hx,add_zero]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (moment_one q r hn ht _ x)
    rw [hitMoment_step,feasible,ite_eq_left hx,mul_one,← mul_assoc,forward_step]
    have h (e : Pair V) :
        timeWeight t x + (gain q r (timeWeight t) x e +
          forward (fun y => avg (gain q r (timeWeight t) y)) L (e ::ₘ x)) ≤
        timeWeight t x * exp t * hitMoment q r t L (e ::ₘ x) := by
      rw [← time_step t e x]
      have hg : gain q r (timeWeight t) x e ≤ timeWeight t (e ::ₘ x) - timeWeight t x := by
        unfold gain
        split
        · exact le_rfl
        · exact sub_nonneg.mpr (time_inc ht (Multiset.le_cons_self x e))
      linarith only [hg,ih (e ::ₘ x)]
    simpa only [avg_const,avg_add,mul_avg] using avg_le h


def firstTime (t : ℝ) (x : Graph V) := activity q r x * timeWeight t x
def timedStage (t : ℝ) (x : Graph V) := stage q r x * timeWeight t x

lemma first_nn (t : ℝ) (x : Graph V) : 0 ≤ firstTime q r t x :=
  mul_nonneg (activity_nonneg _ _ _) (Real.exp_pos _).le

lemma timed_inc (ht : 0 ≤ t) : Monotone (timedStage (V := V) q r t) :=
  fun _ _ h => mul_le_mul (stage_mono q r h) (time_inc ht h)
    (Real.exp_pos _).le (stage_nonneg _ _ _)

lemma timed_nn (t : ℝ) (x : Graph V) : 0 ≤ timedStage q r t x :=
  mul_nonneg (stage_nonneg _ _ _) (Real.exp_pos _).le

lemma hit_triangle (hq : 3 ≤ q) (t : ℝ) (L : ℕ) :
    triangle (firstTime q r t) (activity q r) (L+1) (0 : Graph V) =
    mass (L+1) (fun x : Graph V => activity q r x * orderSum (timedStage q r t) x) := by
  rw [triangle_mass _ _ (by simp [firstTime,zero_active q hq])]
  refine mass_congr _ fun x _ => ?_
  by_cases h : opt q x ≤ r
  · rw [orderSum_congr (F := firstTime q r t) (G := timedStage q r t)
      (x := x) (fun y hy => by
        simp [firstTime,timedStage,activity,feasible,(opt_mono q hy).trans h])]
  · simp [activity,feasible,h]

lemma forward_gain (t : ℝ) (L : ℕ) :
    mass L (fun x : Graph V => avg (gain q r (orderSum (timedStage q r t)) x)) ≤
      mass (L+1) (firstTime (V := V) q r t) := by
  refine gain_bound q r (fun x => ?_) (first_nn _ _ _ _) L
  rw [gain_mark]
  split
  · rename_i h
    simp [orderSum_gain,firstTime,timedStage,activity,feasible,h]
  · rename_i h
    simp [firstTime,activity,feasible,h]

lemma triangle_bound (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ t : ℝ, 0 ≤ t →
        triangle (firstTime q r t) (activity q r) (L+1) (0 : Graph V) ≤
          K * hitMoment q r t L (0 : Graph V) := by
  obtain ⟨K,hK,h⟩ := increasing_occupation Γ
  refine ⟨K * K,mul_pos hK hK,?_⟩
  intro V _ hn q _ hq r L hL t ht
  rw [hit_triangle q r hq,mul_assoc]
  have hw := h hn q hq r L hL (orderSum (timedStage q r t))
    (orderSum_mono (timed_inc q r ht) (timed_nn q r t)) le_rfl
  rw [orderSum_zero,zero_add] at hw
  refine hw.trans (mul_le_mul_of_nonneg_left ((forward_gain q r t L).trans ?_) hK.le)
  have hu := h hn q hq r L hL (timeWeight t) (time_inc ht) (Real.exp_pos _).le
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  have hv := successful_gain q r hn ht L (0 : Graph V)
  rw [time_empty,one_mul] at hv
  rw [time_empty]
  exact hv

end SparseColours.Occ
