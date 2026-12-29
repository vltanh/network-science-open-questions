module

public import LateClique.Anchor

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

def isolationPrice (d : ℕ) := exp (1212*(d:ℝ)^4+5)

lemma isolationPrice_pos (d : ℕ) : 0 < isolationPrice d := Real.exp_pos _

lemma origin_loss (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    loss d k (baseIndex d k) (d*m/2) (emptyGraph : Graph (Fin m)) (anchor d k m) ≤ 5 := by
  have w := base_wide hd hk
  simpa only [Fintype.card_fin] using initial_loss (Fin m) d k (baseIndex d k)
    w.one hk w.side w.high (by rw [Fintype.card_fin]; exact anchor_high hd hk h)

lemma ceiling_bound (w : Wide d k I) :
    ceilingCost d k I + 5 ≤ (1212*(d:ℝ)^4+5) * k := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast w.size
  have hi : (k:ℝ) ≤ I := by exact_mod_cast w.side
  have hI := w.pos
  have hb : ceilingCost d k I ≤ 1212*(d:ℝ)^4*k := by
    rw [ceilingCost,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 1212*(d:ℝ)^4*k by positivity)]
  linarith

lemma envelope_initial (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    envelope d (baseIndex d k) (d*m/2) (emptyGraph : Graph (Fin k))
      (emptyGraph : Graph (Fin m)) (anchor d k m) ≤
      (isolationPrice d * exp (-anchor d k m))^k := by
  let I := baseIndex d k
  let u := anchor d k m
  let J := (emptyGraph : Graph (Fin m))
  have hl : log (loss d k I (d*m/2) J u) ≤ 5 :=
    (Real.log_le_self (loss_pos _ _ _ _ _ _).le).trans (origin_loss hd hk h)
  have hq : k * delay d k I (d*m/2) J u ≤ 5 := by
    rw [delay,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k),Nat.cast_nonneg (α:=ℝ) k]
  have w := base_wide hd hk
  rw [envelope,quota_empty _ _ w.one,isolationPrice,← Real.exp_add,← Real.exp_natCast_mul,
    Real.exp_le_exp]
  unfold J u I at hq
  linarith [overhead_le d k (baseIndex d k) (d*m/2),ceiling_bound w]

lemma cut_price (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) (he : onSides E) :
    process d E ≤ (isolationPrice d * exp (-anchor d k m))^k := by
  have hi := ample_fit hd h
  have w := base_wide hd hk
  have hs := starting_stage (Fin m) w.one (w.high.trans hi) (t:=0)
    (by simp)
  rw [Nat.add_zero] at hs
  let t := d * Fintype.card (Fin k ⊕ Fin m) / 2
  have ht : d*m/2 + deficit d univ (emptyGraph : Graph (Fin k)) / 2 ≤
      t + baseIndex d k := by
    rw [deficit_empty,card_univ,Fintype.card_fin]
    unfold t
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.mul_add]
    omega
  have hb := envelope_bound w he (empty_valid _ _) hs hi ht (anchor d k m)
  rw [remaining,empty_split] at hb
  exact hb.trans (envelope_initial hd hk h)

/-- A uniform bound for a prescribed cut with a small side. See `prop:cut`. -/
theorem cutBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, 1 ≤ k → C*k ≤ m →
      process d (fun G => separated G (leftSide k m)) ≤
        (C*k / (m * (Real.log ((m:ℝ)/k))^(d-1)))^k := by
  let C := max (ample d) (isolationPrice d * baseMass d)
  have hb : ample d ≤ C := le_max_left _ _
  refine ⟨C,zero_lt_one.trans_le ((ample_one d).trans hb),?_⟩
  intro k m hk h
  have hm := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg k)).trans h
  have hp := cut_price hd hk hm (show onSides (fun G => separated G (leftSide k m))
      from fun _ h => h)
  rw [anchor_exp hd hk hm,← mul_div_assoc,← mul_assoc] at hp
  refine le_trans hp (pow_le_pow_left₀ ?_ ?_ _)
  · have hl := (ample_bounds hk hm).2.1
    have := zero_lt_one.trans_le hl
    have := isolationPrice_pos d
    have := mass_pos hd
    positivity
  have hlog := zero_lt_one.trans_le (ample_bounds hk hm).2.1
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)) (by positivity)

end LateClique
