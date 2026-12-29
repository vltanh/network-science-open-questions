module

public import LateClique.Exterior

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k i I j t : ℕ} {G : Graph V} {x y : ℝ}

structure Wide (d k I : ℕ) : Prop where
  degree : 3 ≤ d
  size : 1 ≤ k
  index : 100*d^2*k ≤ I

lemma Wide.high (w : Wide d k I) : 100*d^2 ≤ I :=
  le_trans (Nat.le_mul_of_pos_right _ w.size) w.index

lemma Wide.side (w : Wide d k I) : k ≤ I := by
  have hd := w.degree
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) w.index

lemma Wide.pos (w : Wide d k I) : 1 ≤ I := w.size.trans w.side

lemma Wide.one (w : Wide d k I) : 1 ≤ d := (by have := w.degree; omega)

def decay (I i : ℕ) : ℝ := exp (-log ((i:ℝ)/I)/6)

def toll (d k I i : ℕ) : ℝ := rawCost d k i * exp (5/6*log ((i:ℝ)/I))

def ceilingCost (d k I : ℕ) : ℝ := 1212 * (d:ℝ)^4 * k^2/I

def overhead (d k I i : ℕ) : ℝ := ceilingCost d k I * (1-decay I i)

lemma decay_pos (I i : ℕ) : 0 < decay I i := Real.exp_pos _

lemma decay_le (hI : 1 ≤ I) (hi : I ≤ i) : decay I i ≤ 1 := by
  have h : (I:ℝ) ≤ i := by exact_mod_cast hi
  have hh := Real.log_nonneg ((one_le_div (by positivity)).mpr h)
  exact Real.exp_le_one_iff.mpr (by linarith)

lemma decay_zero (I : ℕ) (hI : 1 ≤ I) : decay I I = 1 := by
  unfold decay
  simp [div_self (by positivity : (I:ℝ) ≠ 0)]

lemma toll_nonneg (d k I i : ℕ) : 0 ≤ toll d k I i := by
  unfold toll rawCost
  positivity

lemma ceiling_nonneg (d k I : ℕ) : 0 ≤ ceilingCost d k I := by
  unfold ceilingCost
  positivity

lemma overhead_le (d k I i : ℕ) : overhead d k I i ≤ ceilingCost d k I := by
  apply mul_le_of_le_one_right (ceiling_nonneg _ _ _)
  exact sub_le_self _ (decay_pos _ _).le

lemma toll_eq (w : Wide d k I) (hi : I ≤ i) :
    toll d k I i = (d:ℝ)^2*k^2*decay I i/(I*i) := by
  have hI := w.pos
  have hi' := hI.trans hi
  have he : exp (5/6*log ((i:ℝ)/I)) = decay I i * (i:ℝ)/I := by
    rw [mul_div_assoc,decay,show 5/6*log ((i:ℝ)/I) =
      -log ((i:ℝ)/I)/6 + log ((i:ℝ)/I) by ring,Real.exp_add,Real.exp_log (by positivity)]
  rw [toll,rawCost,he]
  field_simp

lemma toll_small (w : Wide d k I) (hi : I ≤ i) : toll d k I i ≤ 1/2 := by
  have hI := w.pos
  have hi' := hI.trans hi
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast w.one
  have h : 100*(d:ℝ)^2*k ≤ I := by exact_mod_cast w.index
  have hl : 2*(d:ℝ)*k ≤ I := by
    linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : 2 ≠ 0))
      (Nat.cast_nonneg k),show 0 ≤ (d:ℝ)*k by positivity]
  rw [toll_eq w hi,div_le_iff₀ (by positivity)]
  have hp := mul_le_mul_of_nonneg_left (decay_le hI hi)
    (show 0 ≤ (d:ℝ)^2*k^2 by positivity)
  have hq := pow_le_pow_left₀ (by positivity) hl 2
  have hr := mul_le_mul_of_nonneg_left (show (I:ℝ) ≤ i by exact_mod_cast hi)
    (Nat.cast_nonneg I)
  linarith [sq_nonneg (I:ℝ)]

lemma decay_step (hI : 1 ≤ I) (hi : I ≤ i) :
    decay I (i+1) * (1/(6*((i+1:ℕ):ℝ))) ≤ decay I i - decay I (i+1) := by
  have hi' := hI.trans hi
  have hq := Real.log_le_sub_one_of_pos (show 0 < (i:ℝ)/((i+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hq
  have he : (i:ℝ)/((i+1:ℕ):ℝ) - 1 = -1/((i+1:ℕ):ℝ) := by push_cast; field_simp; ring
  rw [he] at hq
  let u := (log ((i+1:ℕ):ℝ)-log i)/6
  have hu : 1/(6*((i+1:ℕ):ℝ)) ≤ u := by unfold u; rw [mul_comm,← div_div]; simp only [neg_div] at hq; linarith
  have hh : decay I (i+1) * exp u = decay I i := by
    unfold decay u
    rw [← Real.exp_add,Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    congr 1
    ring
  rw [← hh,le_sub_iff_add_le]
  have hx := mul_le_mul_of_nonneg_left ((add_le_add_left hu 1).trans (Real.add_one_le_exp _))
    (decay_pos I (i+1)).le
  linarith

lemma toll_dominates (w : Wide d k I) (hi : I ≤ i) :
    exteriorCost d k i ≤ 200*(d:ℝ)^2*toll d k I i := by
  have hI := w.pos
  have h : (I:ℝ) ≤ i := by exact_mod_cast hi
  have hl := Real.log_nonneg ((one_le_div (by positivity)).mpr h)
  have he : 1 ≤ exp (5/6*log ((i:ℝ)/I)) := Real.one_le_exp_iff.mpr (by positivity)
  rw [toll,← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right ?_ he)
  · unfold rawCost exteriorCost
    exact le_of_eq (by ring)
  unfold rawCost
  positivity

lemma overhead_step (w : Wide d k I) (hi : I ≤ i) :
    exteriorCost d k (i+1) + 2*toll d k I (i+1) ≤
      overhead d k I (i+1) - overhead d k I i := by
  have hi' := hi.trans (Nat.le_succ i)
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast w.one
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ hd (n:=2))
    (toll_nonneg d k I (i+1))
  have h2 := toll_dominates w hi'
  refine le_trans (b := 202*(d:ℝ)^2*toll d k I (i+1)) (by linarith) ?_
  have h := mul_le_mul_of_nonneg_left (decay_step w.pos hi) (ceiling_nonneg d k I)
  exact le_trans (le_of_eq (by rw [toll_eq w hi',ceilingCost]; ring))
    (le_trans h (le_of_eq (by unfold overhead; ring)))

lemma overhead_gap (w : Wide d k I) {M : ℕ} (hm : I ≤ M) (hi : M ≤ i) :
    0 ≤ overhead d k I i - overhead d k I M := by
  induction i,hi using Nat.le_induction with
  | base => exact sub_nonneg.mpr le_rfl
  | succ i hi ih =>
    have he := overhead_step w (hm.trans hi)
    have hc : 0 ≤ exteriorCost d k (i+1) := by unfold exteriorCost; positivity
    linarith [toll_nonneg d k I (i+1)]

lemma toll_spend (w : Wide d k I) (hi : I ≤ i) :
    exp (overhead d k I i + exteriorCost d k (i+1) - overhead d k I (i+1)) ≤
      1 - toll d k I (i+1) := by
  let a := toll d k I (i+1)
  have h0 := toll_nonneg d k I (i+1)
  have h1 := toll_small w (hi.trans (Nat.le_succ i))
  refine le_trans (b:=exp (-(2*a))) (Real.exp_le_exp.mpr ?_) ?_
  · unfold a
    linarith [overhead_step w hi]
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a)) (by linarith))
  unfold a
  nlinarith

lemma drift_compare (w : Wide d k I) (hi : I ≤ i) {a : ℝ} (h : a ≤ drift I i) :
    2/(d:ℝ)*a ≤ 5/6*log ((i:ℝ)/I) := by
  have hd : 3 ≤ (d:ℝ) := by exact_mod_cast w.degree
  have hI := w.pos
  have hn : (I:ℝ) ≤ i := by exact_mod_cast hi
  have hl := Real.log_nonneg ((one_le_div (by positivity)).mpr hn)
  unfold drift at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hd hl]

end LateClique
