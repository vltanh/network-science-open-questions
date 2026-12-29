module

public import LateClique.SplitGraph
public import LateClique.InitialLoss

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

variable {a z : ℝ}

def quota (d : ℕ) (G : Graph (Fin k)) : ℝ := (deficit d univ G:ℝ) / d

def exteriorCost (d k i : ℕ) : ℝ := 200*(d:ℝ)^4*k^2/(i:ℝ)^2

def rawCost (d k i : ℕ) : ℝ := (d:ℝ)^2*k^2/(i:ℝ)^2

lemma quota_bounds (hd : 1 ≤ d) (G : Graph (Fin k)) :
    0 ≤ quota d G ∧ quota d G ≤ #(active d univ G) ∧ (#(active d univ G):ℝ) ≤ k := by
  unfold quota
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · rw [mul_comm]
    exact_mod_cast (active_bounds d univ G).2
  exact_mod_cast (card_le_univ (active d univ G)).trans (by simp)

lemma quota_empty (d k : ℕ) (hd : 1 ≤ d) : quota d (emptyGraph : Graph (Fin k)) = k := by
  rw [quota,deficit_empty,card_univ,Fintype.card_fin,Nat.cast_mul]
  field_simp

lemma quota_link (hg : Valid d univ G) (hp : (x,y) ∈ options d univ G) :
    quota d (link G x y) = quota d G - 2/d := by
  rw [quota,quota,← deficit_link hg.simple hp,Nat.cast_add,Nat.cast_ofNat,← sub_div,
    add_sub_cancel_right]

lemma inner_size (d : ℕ) (G : Graph (Fin k)) : #(options d univ G) ≤ k^2 :=
  (card_options_upper d univ G).trans (Nat.pow_le_pow_left
    ((card_le_univ _).trans (by simp)) _)

lemma inner_bound (s : Stage d i J) (G : Graph (Fin k)) :
    (#(options d univ G):ℝ) / #(options d univ J) ≤ rawCost d k i := by
  have hp := s.pos
  unfold rawCost
  rw [div_le_div_iff₀ s.card_pos (by positivity)]
  have hg : (#(options d univ G):ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast inner_size d G
  exact le_trans (mul_le_mul hg s.denominator (sq_nonneg _) (sq_nonneg _))
    (le_of_eq (by ring))

lemma inner_price (s : Stage d i J) (G : Graph (Fin k)) :
    (#(options d univ G):ℝ) / splitCount d G J ≤ rawCost d k i := by
  refine le_trans (div_le_div_of_nonneg_left (by positivity) s.card_pos ?_) (inner_bound s G)
  rw [splitCount]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma exterior_ratio (s : Stage d i J) (G : Graph (Fin k)) :
    (#(options d univ J):ℝ) / splitCount d G J =
      1/(1 + #(active d univ G) * ratio d J +
        (#(options d univ G):ℝ) / #(options d univ J)) := by
  have hp := s.card_pos
  rw [ratio_eq,splitCount]
  field_simp
  ring

lemma cost_ratio (s : Stage d i J) (ha : 0 ≤ a) (ha' : a ≤ k) (hk : 1 ≤ k) :
    a^2 * (ratio d J)^2 + 4*a*(ratio d J)^2 ≤ exteriorCost d k i := by
  have hl : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : a^2+4*a ≤ 5*(k:ℝ)^2 := by nlinarith
  have hh := pow_le_pow_left₀ (ratio_nonneg d J) s.ratio_bound 2
  rw [← add_mul]
  apply le_trans (mul_le_mul hp hh (sq_nonneg _) (by positivity))
  rw [exteriorCost]
  have hi := s.pos
  field_simp
  nlinarith [show 0 ≤ (d:ℝ)^4 * (k:ℝ)^2 by positivity]

lemma reciprocal_exp (ha : 0 ≤ a) : 1/(1+a) ≤ exp (-a+a^2) := by
  have h : 1/(1+a) - 1 ≤ -a+a^2 := by
    field_simp
    linarith [show 0 ≤ a^3 by positivity]
  simpa using le_trans (Real.add_one_le_exp _) (Real.exp_le_exp.mpr h)

lemma exterior_price (s : Stage d i J) (G : Graph (Fin k)) (hk : 1 ≤ k) :
    (#(options d univ J):ℝ) / splitCount d G J ≤
      exp (-(quota d G)*stepSize d J + exteriorCost d k i) := by
  obtain ⟨ha,hb,hc⟩ := quota_bounds s.degree G
  have hr := ratio_nonneg d J
  rw [exterior_ratio s]
  have h : quota d G*ratio d J ≤ #(active d univ G) * ratio d J :=
    mul_le_mul_of_nonneg_right hb hr
  have hq : 0 ≤ (#(options d univ G):ℝ) / #(options d univ J) := by positivity
  refine le_trans (one_div_le_one_div_of_le (by positivity :
    0 < 1 + quota d G * ratio d J) (by linarith)) ?_
  refine le_trans (reciprocal_exp (by positivity)) (Real.exp_le_exp.mpr ?_)
  rw [step_eq]
  linarith [cost_ratio s ha (hb.trans hc) hk]

lemma raw_le_exterior (hd : 1 ≤ d) (k i : ℕ) : rawCost d k i ≤ exteriorCost d k i := by
  have hl : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hh := pow_le_pow_right₀ hl (by decide : 2 ≤ 4)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (d:ℝ)^2 ≤ 200*(d:ℝ)^4 from by linarith [show 0 ≤ (d:ℝ)^4 by positivity])
    (sq_nonneg _)) (sq_nonneg _)

lemma exterior_min_price (s : Stage d i J) (G : Graph (Fin k)) :
    exp (-(k:ℝ)*stepSize d J - exteriorCost d k i) ≤
      (#(options d univ J):ℝ) / splitCount d G J := by
  have hr := ratio_nonneg d J
  have hk := mul_le_mul_of_nonneg_right (quota_bounds s.degree G).2.2 hr
  have hh : ratio d J ≤ stepSize d J := by rw [step_eq]; nlinarith
  have hc := (inner_bound s G).trans (raw_le_exterior s.degree _ _)
  rw [exterior_ratio s,show -(k:ℝ)*stepSize d J-exteriorCost d k i =
    -(k*stepSize d J+exteriorCost d k i) by ring,Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)])
    (Real.add_one_le_exp _)

end LateClique
