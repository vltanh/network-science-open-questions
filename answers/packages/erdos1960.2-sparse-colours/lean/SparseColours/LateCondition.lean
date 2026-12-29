module

public import SparseColours.Herbst

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {L Γ : ℕ} (q : ℕ) [NeZero q] (r : ℕ)
open Real (exp)

def fullHit (q : ℕ) [NeZero q] (r : ℕ) (ω : Fresh V (lengthAll V)) :=
  total (feasible q r) 0 ω.val

def simpleMean (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r L : ℕ) :=
  avg (fun ω : Fresh V L => total (feasible q r) 0 ω.val)

lemma mean_le_full (hl : L ≤ lengthAll V) :
    simpleMean V q r L ≤ avg (fullHit (V := V) q r) := by
  unfold simpleMean
  rw [← avg_initial hl le_rfl]
  exact avg_le fun ω => (cap_total (feasible_anti q r) (feasible_nonneg q r) hl 0 ω.val).1

lemma compare_mean (hn : 2 ≤ Fintype.card V) (hl : L ≤ Γ * Fintype.card V)
    (hL : L ≤ lengthAll V) :
    let f := fun ω : Fin L → Pair V => total (feasible q r) 0 ω
    (avg f - simpleMean V q r L)^2 ≤ penalty Γ * variance f := by
  intro f
  have := pair_nonempty hn
  have := Fintype.card_pos_iff.mp (fresh_pos hL)
  have h := fresh_avg hn hl hL (f:=fun ω => (avg f - f ω)^2) (fun _ => sq_nonneg _)
  have he := centered (fun ω : Fresh V L => f ω.val) (avg f)
  change _ = _ + (avg f - simpleMean V q r L)^2 at he
  rw [he,centered,sub_self] at h
  linarith only [h,variance_nonneg (fun ω : Fresh V L => f ω.val)]

def overrun (q : ℕ) [NeZero q] (r : ℕ) (ω : Fin L → Pair V) :=
  if L < lengthAll V then feasible q r (lastGraph 0 ω) else 0

lemma overrun_nn (ω : Fin L → Pair V) : 0 ≤ overrun q r ω := by
  unfold overrun
  split
  · exact feasible_nonneg _ _ _
  · exact le_rfl

lemma overrun_bound (hq : 3 ≤ q) {R : ℕ} (hr : r ≤ R * Fintype.card V)
    (hL : L = min (horizon q R * Fintype.card V) (lengthAll V)) :
    avg (fun ω : Fin L → Pair V => overrun q r ω) ≤ exp (-(Fintype.card V:ℝ)) := by
  by_cases h : L < lengthAll V
  · have hh : L = horizon q R * Fintype.card V := by omega
    rw [hh] at h
    have ht : 2*q ≤ Fintype.card V := by
      have h1 : 2*q ≤ horizon q R := by
        unfold horizon
        exact (by linarith : 2*q ≤ 4*q).trans (Nat.le_mul_of_pos_right _ (by omega))
      by_contra! ht'
      have hh' := Nat.mul_le_mul_right (Fintype.card V) (ht'.le.trans h1)
      have hs : lengthAll V ≤ (Fintype.card V)^2 := Nat.choose_le_pow _ _
      rw [sq] at hs
      omega
    subst L
    have hx : min (horizon q R * Fintype.card V) (lengthAll V) =
        horizon q R * Fintype.card V := min_eq_left h.le
    simp only [overrun,hx,ite_eq_left h,last_avg]
    exact improbable q ht hr
  · simp only [overrun,ite_eq_right h,avg_zero]
    exact (Real.exp_pos _).le

lemma cap_event (hL : L ≤ lengthAll V) (b : ℝ) (ω : Fresh V (lengthAll V)) :
    (if b ≤ fullHit q r ω then (1:ℝ) else 0) ≤
      (if b ≤ total (feasible q r) 0 (initial hL ω).val then 1 else 0) +
        overrun q r (initial hL ω).val := by
  rcases hL.eq_or_lt with h|h
  · subst L
    exact le_add_of_nonneg_right (overrun_nn _ _ _)
  rw [overrun,ite_eq_left h]
  have hh := (cap_total (feasible_anti q r) (feasible_nonneg q r) hL 0 ω.val).2
  change fullHit q r ω ≤ total (feasible q r) 0 (initial hL ω).val +
    (lengthAll V:ℝ) * feasible q r (lastGraph 0 (initial hL ω).val) at hh
  unfold feasible at *
  split_ifs at * <;> linarith



lemma markov_late {A : Type} [Fintype A] {f : A → ℝ} {t D : ℝ} (ht : 0 ≤ t)
    (h : avg (fun ω => exp (t*(f ω - avg f))) ≤ exp D) (b : ℝ) :
    avg (fun ω => if b ≤ f ω then (1:ℝ) else 0) ≤ exp (D + t*(avg f - b)) := by
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [← avg_mul]
  apply avg_le
  intro ω
  rw [← Real.exp_add]
  split
  · rename_i hh
    exact Real.one_le_exp_iff.mpr (by linarith only [mul_nonneg ht (sub_nonneg.mpr hh)])
  · exact (Real.exp_pos _).le

lemma fresh_event (hn : 2 ≤ Fintype.card V) (hl : L ≤ Γ * Fintype.card V)
    (hL : L ≤ lengthAll V) (b : ℝ) :
    avg (fun ω : Fresh V (lengthAll V) => if b ≤ fullHit q r ω then (1:ℝ) else 0) ≤
    penalty Γ * (avg (fun ω : Fin L → Pair V =>
      if b ≤ total (feasible q r) 0 ω then (1:ℝ) else 0) +
      avg (fun ω : Fin L → Pair V => overrun q r ω)) := by
  let g := fun ω : Fin L → Pair V =>
    (if b ≤ total (feasible q r) 0 ω then (1:ℝ) else 0) + overrun q r ω
  refine (avg_le (cap_event q r hL b)).trans ?_
  rw [avg_initial hL le_rfl (fun τ => g τ.val),← avg_add]
  exact fresh_avg hn hl hL (f := g) (fun ω =>
    add_nonneg (by split <;> simp) (overrun_nn _ _ _))

end SparseColours.Occ
