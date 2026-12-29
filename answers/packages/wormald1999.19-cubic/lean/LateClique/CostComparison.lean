module

public import LateClique.TerminalError

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

variable {z : ℝ} {E : Graph (Fin k ⊕ Fin m) → Prop}

variable {M : ℕ}

variable {a ε η u y' : ℝ}


def stageCost (d k M : ℕ) : ℝ := 200*(d:ℝ)^4*k^2/M

def remainderCost (d k I M : ℕ) : ℝ := ceilingCost d k I * decay I M

def outsideGain (d k m : ℕ) : ℝ := (isolationPrice d * exp (-anchor d k m))^k

lemma chargeAt_bound (d k M i : ℕ) : chargeAt d k M i ≤ stageCost d k M := by
  have hp : 0 ≤ 200*(d:ℝ)^4*k^2 := by positivity
  rw [stageCost,div_eq_mul_one_div,chargeAt]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp

lemma remainder_bound (d k I M i : ℕ) :
    overhead d k I i - overhead d k I M ≤ remainderCost d k I M := by
  have h := overhead_le d k I i
  unfold remainderCost overhead
  unfold overhead at h
  linarith

lemma remainder_nonneg (d k I M : ℕ) : 0 ≤ remainderCost d k I M :=
  mul_nonneg (ceiling_nonneg _ _ _) (decay_pos _ _).le

lemma outsideGain_bound (w : Wide d k I) (x : ℝ) (m : ℕ) :
    exp (-(k:ℝ)*x) * inflation d k I x (anchor d k m) ≤ outsideGain d k m := by
  rw [outsideGain,inflation,isolationPrice,← Real.exp_add,← Real.exp_add,
    ← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith [ceiling_bound w]

lemma outsideGain_nonneg (d k m : ℕ) : 0 ≤ outsideGain d k m := by
  unfold outsideGain isolationPrice
  positivity

lemma clock_nonneg (d m M : ℕ) (ε : ℝ) : 0 ≤ clockSuccess d m M ε :=
  track_nonneg _ _ _ _ (good_nonneg _ _)

lemma horizon_process (he : Even (d*m)) (E : Graph (Fin k ⊕ Fin m) → Prop) :
    process d E = remaining d E (d*m/2+d*k/2) emptyGraph emptyGraph := by
  rw [process,remaining,empty_split,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.mul_add]
  have hh := Nat.two_mul_div_two_of_even he
  congr 1
  omega

lemma direct_lower (hd : 3 ≤ d) (he : onSides E) (hem : Even (d*m))
    (hM : 100*d^2 ≤ M) (hm : M ≤ d*m/2)
    (ha : endCost d M E a) (ε : ℝ) :
    exp (-stageCost d k M) * (exp (-(k:ℝ)*center d m M) *
      (exp (-(k:ℝ)*ε) * a * clockSuccess d m M ε)) ≤ process d E := by
  let t := d*m/2-M
  let J := (emptyGraph : Graph (Fin m))
  have ht : M+t = d*m/2 := by unfold t; omega
  have hs : ExactStage d (M+t) J := start_exact (Fin m) (d:=d)
    (by simpa using hem) (by rw [Fintype.card_fin]; omega)
  have hd' : 1 ≤ d := by omega
  have h1 := track_exact_compare hs hd' hM (center d m M)
    (fun F hF u => payoff_lower ha hF ε u)
  rw [track_scale] at h1
  have h2 := continuation_lower he (hs.stage hd' (hM.trans (Nat.le_add_right _ _))) hM
    (center d m M)
  rw [ht,← horizon_process hem] at h2
  refine le_trans ?_ h2
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (chargeAt_bound d k M _)))
    (continuation_nonneg _ _ _ _ _ _)

def failureCost (d m M : ℕ) (ε η : ℝ) : ℝ :=
  η * 5 + η⁻¹ * (1-clockSuccess d m M ε)

lemma failure_nonneg (d m M : ℕ) (ε : ℝ) (hη : 0 < η) :
    0 ≤ failureCost d m M ε η :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr (clock_upper _ _ _ _)))

lemma direct_upper (hd : 3 ≤ d) (hk : 1 ≤ k) (he : onSides E) (hem : Even (d*m))
    (h : ample d*k ≤ m) (hM : baseIndex d k ≤ M) (hm : M ≤ d*m/2)
    (ha : endCost d M E a) (ha' : 0 ≤ a) (ε : ℝ) (hη : 0 < η) :
    process d E ≤ exp (stageCost d k M) *
        (exp (-(k:ℝ)*center d m M) * (exp (k*ε) * a) +
          outsideGain d k m * failureCost d m M ε η) +
        remainderCost d k (baseIndex d k) M * outsideGain d k m := by
  let I := baseIndex d k
  let t := d*m/2-M
  let J := (emptyGraph : Graph (Fin m))
  let x := center d m M
  let z := anchor d k m
  have w := base_wide hd hk
  have ht : M+t = d*m/2 := by unfold t; omega
  have hs : ExactStage d (M+t) J := start_exact (Fin m) (d:=d)
    (by simpa using hem) (by rw [Fintype.card_fin]; omega)
  have h1 := average_weight w hM he ha ha' hs x z ε hη
  rw [ht] at h1
  have h2 := continuation_upper w hM he
    (hs.stage w.one (w.high.trans (hM.trans (Nat.le_add_right _ _)))) x z
  rw [ht,← horizon_process hem] at h2
  apply le_trans h2
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (chargeAt_bound d k M _)) (continuation_nonneg _ _ _ _ _ _))
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    unfold continuation
    refine le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) ?_
    rw [mul_add]
    apply add_le_add le_rfl
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (outsideGain_bound w x m)
      (failure_nonneg d m M ε hη))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    exact add_le_add (mul_le_mul_of_nonneg_left (origin_loss hd hk h) hη.le) le_rfl
  exact mul_le_mul (remainder_bound _ _ _ _ _) (envelope_initial hd hk h)
    (envelope_pos _ _ _ _ _ _).le (remainder_nonneg _ _ _ _)

end LateClique
