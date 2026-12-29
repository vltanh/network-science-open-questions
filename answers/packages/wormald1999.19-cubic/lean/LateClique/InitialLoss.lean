module

public import LateClique.TimeScale

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k i I j t : ℕ} {G : Graph V} {x y : ℝ}

lemma track_below (d t : ℕ) (G : Graph V) {f g : Graph V → ℝ → ℝ} (hx : x ≤ y)
    (h : ∀ J z, z ≤ y → f J z ≤ g J z) : track d f t G x ≤ track d g t G x := by
  induction t generalizing G x with
  | zero => exact h _ _ hx
  | succ t ih =>
    rw [track,track]
    split
    · exact div_le_div_of_nonneg_right
        (sum_le_sum fun _ _ => ih _ ((sub_le_self _ (step_nonneg d G)).trans hx)) (by positivity)
    exact ih G hx

lemma track_sum {A : Type} (d t : ℕ) (G : Graph V) (x : ℝ)
    (S : Finset A) (f : A → Graph V → ℝ → ℝ) :
    track d (fun J z => ∑ a ∈ S, f a J z) t G x =
      ∑ a ∈ S, track d (f a) t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [track]
    split
    · rename_i hn
      simp only [ih,track,ite_eq_left hn]
      rw [sum_comm]
      simp only [div_eq_mul_inv,sum_mul]
    rename_i hn
    simp only [ih,track,ite_eq_right hn]

def levelCost {V : Type} (k I i b : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  exp (2*k*((b:ℝ)+1)) * early G (x+(-(drift I i)-b))

omit [Fintype V] in
lemma level_nonneg (k I i b : ℕ) (G : Graph V) (x : ℝ) : 0 ≤ levelCost k I i b G x := by
  unfold levelCost early
  split <;> positivity

omit [Fintype V] in
lemma level_majorant (hI : 1 ≤ I) (hi : I ≤ i) (k : ℕ) (G : Graph V) (hx : x ≤ y) :
    earlyCost k I i G x ≤ ∑ b ∈ range (⌊y⌋₊+1), levelCost k I i b G x := by
  unfold earlyCost
  split
  · rename_i hh
    let b := ⌊x-drift I i⌋₊
    have hb : b ∈ range (⌊y⌋₊+1) := mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono ((sub_le_self _ (drift_nonneg hI hi)).trans hx)))
    apply le_trans _ (single_le_sum (f := fun b => levelCost k I i b G x)
      (fun _ _ => level_nonneg _ _ _ _ _ _) hb)
    have hz : 0 ≤ x + (-drift I i - b) := by
      have he : (b:ℝ) ≤ x-drift I i := Nat.floor_le (sub_nonneg.mpr hh.le)
      linarith
    rw [levelCost,early,ite_eq_left hz,mul_one,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
  exact sum_nonneg fun _ _ => level_nonneg _ _ _ _ _ _

lemma level_estimate (V : Type) [Fintype V] (d k I i b : ℕ) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hI : k ≤ I) (hh : 100*d^2 ≤ I) (hi : I ≤ i)
    (ht : i ≤ d * Fintype.card V / 2) (hm : highMass d (Fintype.card V) I y) :
    track d (levelCost k I i b) (d * Fintype.card V / 2 - i)
      (emptyGraph : Graph V) y ≤ (1/2)^i * (1/2)^b := by
  unfold levelCost
  rw [track_scale,track_shift]
  by_cases hx : 0 ≤ y + (-drift I i - b)
  · have hr := rapidExposure (V:=V) d i (d * Fintype.card V / 2 - i) hd (hh.trans hi)
      (by omega) _ (1/2) hx (by norm_num) le_rfl
    exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans (high_tail hd hk hI hi hm hx)
  unfold early
  rw [track_left_zero _ _ _ (lt_of_not_ge hx),mul_zero]
  positivity

lemma initial_loss (V : Type) [Fintype V] (d k I : ℕ) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hI : k ≤ I) (hh : 100*d^2 ≤ I)
    (hm : highMass d (Fintype.card V) I y) :
    loss d k I (d * Fintype.card V / 2) (emptyGraph : Graph V) y ≤ 5 := by
  let n := d * Fintype.card V / 2
  let S := range (⌊y⌋₊+1)
  have hb (i) (hi : i ∈ Icc I n) :
      track d (earlyCost k I i) (n-i) (emptyGraph : Graph V) y ≤ 2 * (1/2)^i := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    refine le_trans (track_below _ _ _ le_rfl (fun J z hz =>
      level_majorant (hk.trans hI) hl k J hz)) ?_
    rw [track_sum]
    apply le_trans (sum_le_sum fun b _ => level_estimate V d k I i b hd hk hI hh hl hr hm)
    rw [← mul_sum,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (dyadic_sum S) (by positivity)
  have hl := sum_le_sum hb
  rw [← mul_sum] at hl
  exact le_trans (add_le_add le_rfl hl) (by linarith [dyadic_sum (Icc I n)])

end LateClique
