module

public import LastCycles.StoppingLevel
public import LateClique.InitialLoss

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}


def violation (d n i : ℕ) (_ : Graph V) (x : ℝ) : ℝ :=
  if regularSpeed d n i (-x) then 0 else 1

def penalty (d n l r i : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  (cap d l * i)^r * violation d n i G x

def risk (d l r I i : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  ∑ j ∈ Icc I i, track d (penalty d (Fintype.card V) l r j) (i-j) G (-x)

omit [Fintype V] in
lemma penalty_nonneg (d n l r i : ℕ) (G : Graph V) (x : ℝ) :
    0 ≤ penalty d n l r i G x := by
  have := cap_nonneg d l
  unfold penalty violation
  split <;> positivity

lemma risk_nonneg (d l r I i : ℕ) (G : Graph V) (x : ℝ) : 0 ≤ risk d l r I i G x :=
  sum_nonneg fun _ _ => track_nonneg _ _ _ _ (penalty_nonneg _ _ _ _ _)

lemma risk_violation (hi : I ≤ i) (l r : ℕ)
    (hc : ¬ regularSpeed d (Fintype.card V) i x) (G : Graph V) :
    (cap d l * i)^r ≤ risk d l r I i G x := by
  have h := single_le_sum
    (f := fun j => track d (penalty d (Fintype.card V) l r j) (i-j) G (-x))
    (fun _ _ => track_nonneg _ _ _ _ (penalty_nonneg _ _ _ _ _))
    (mem_Icc.mpr ⟨hi,le_rfl⟩)
  rwa [Nat.sub_self,track,penalty,violation,neg_neg,ite_eq_right hc,mul_one] at h

lemma risk_step (s : Stage d (i+1) G) (hi : I ≤ i) (l r : ℕ) (x : ℝ) :
    (∑ p ∈ options d univ G, risk d l r I i (link G p.1 p.2) (x+stepSize d G)) ≤
      #(options d univ G) * risk d l r I (i+1) G x := by
  unfold risk
  rw [sum_Icc_succ_top (hi.trans (Nat.le_succ i)),sum_comm,mul_add,mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg s.card_pos.le
    (track_nonneg _ _ _ _ (penalty_nonneg _ _ _ _ _))))
  apply sum_le_sum
  intro j hj
  have hle := (mem_Icc.mp hj).2
  rw [show i+1-j=i-j+1 by omega,track,ite_eq_left s.live,mul_div_cancel₀ _ s.card_pos.ne',
    show -(x+stepSize d G) = -x-stepSize d G by ring]

lemma track_violation (V : Type) [Fintype V] (hd : 1 ≤ d)
    (hi : 100*d^2 ≤ i) (ht : t+i = d * Fintype.card V/2) :
    track d (violation d (Fintype.card V) i) t (emptyGraph : Graph V) 0 ≤ exp (-8*i) := by
  have hip : 0 < i := lt_of_lt_of_le (by positivity) hi
  by_cases hn : 40*(i:ℝ) ≤ Fintype.card V
  · obtain ⟨T,hT,he⟩ := threshold_exists hd hip hn
    refine le_trans (track_below (g:=fun J z => early J (z+T)) d t _ (le_refl 0) ?_) ?_
    · intro J z hz
      unfold violation early
      split
      · split <;> norm_num
      rename_i h
      rw [ite_eq_left]
      apply le_of_not_gt
      intro hh
      exact h ((mul_le_mul_of_nonneg_left (poisson_antitone _ hT
        (show T ≤ -z by linarith)) (Nat.cast_nonneg _)).trans he.le)
    rw [track_shift _ _ early,zero_add]
    refine (rapidExposure d i t hd hi ht T (1/2) hT (by norm_num) le_rfl).trans ?_
    rw [he,Real.exp_le_exp]
    linarith [show (1:ℝ) ≤ i by exact_mod_cast hip]
  refine le_trans (track_below (g:=fun _ _ => 0) d t _ (le_refl 0) ?_) ?_
  · intro J z hz
    rw [violation,ite_eq_left]
    exact (mul_le_of_le_one_right (by positivity)
      (poisson_le _ (neg_nonneg.mpr hz))).trans (le_of_not_ge hn)
  rw [track_const]
  positivity

def priceRisk (d l r I : ℕ) := 2 * cap d l ^ r * r.factorial * exp (-(I:ℝ))

lemma track_penalty (V : Type) [Fintype V] (hd : 1 ≤ d)
    (hI : 100*d^2 ≤ I) (hi : i ∈ Icc I (d * Fintype.card V / 2)) (l r : ℕ) :
    track d (penalty d (Fintype.card V) l r i) (d * Fintype.card V/2-i)
      (emptyGraph : Graph V) 0 ≤
      (cap d l ^ r * r.factorial * exp (-(I:ℝ))) * (1/2:ℝ)^i := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have hc := cap_nonneg d l
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (i:ℝ) (Nat.cast_nonneg _) r)
  unfold penalty
  rw [track_scale,mul_pow]
  have he : exp ((i:ℝ) + -8*i) ≤ exp (-(I:ℝ)) * (1/2)^i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_nat_bound i) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [Nat.cast_le (α:=ℝ) |>.mpr h₁,Nat.cast_nonneg (α:=ℝ) i]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp
    (pow_nonneg hc r)) (track_violation (t:=d * Fintype.card V/2-i) V hd
      (hI.trans h₁) (by omega))
    (track_nonneg _ _ _ _ (by intro J z; unfold violation; split <;> norm_num)) (by positivity)) ?_
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ cap d l ^ r * r.factorial by positivity)
  rw [Real.exp_add] at hb
  convert hb using 1 <;> ring

lemma risk_initial (V : Type) [Fintype V] (hd : 1 ≤ d)
    (hI : 100*d^2 ≤ I) (l r : ℕ) :
    risk d l r I (d * Fintype.card V/2) (emptyGraph : Graph V) 0 ≤ priceRisk d l r I := by
  have hc := cap_nonneg d l
  unfold risk
  simp only [neg_zero]
  refine (sum_le_sum fun i hi => track_penalty V hd hI hi l r).trans ?_
  rw [← mul_sum,priceRisk]
  refine (mul_le_mul_of_nonneg_left (dyadic_sum _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma priceRisk_zero (d l r : ℕ) :
    Filter.Tendsto (priceRisk d l r) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  unfold priceRisk
  simpa only [mul_zero,Function.comp_apply] using h.const_mul (2 * cap d l ^ r * r.factorial)

end LastCycles
