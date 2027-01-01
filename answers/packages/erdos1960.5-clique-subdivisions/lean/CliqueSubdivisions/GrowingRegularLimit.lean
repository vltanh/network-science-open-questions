module

public import CliqueSubdivisions.GrowingRegularFinite

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket.Window

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Bare Pivot Forest Histogram

variable {n D d : ℕ} {α β γ δ ε z : ℝ}

private lemma left_supply (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-ε ≤ prob (weights D (leftShift D α) n) (lower D (targets α n)) := by
  by_cases he : D = 4
  · refine Eventually.of_forall fun n => ?_
    simpa [lower,he,prob,weights_sum] using (sub_le_self (1:ℝ) hε.le)
  have hD := h.degree
  have hd : 4 ≤ D-1 := by omega
  have ht : exponent D (leftShift D α) (D-1+1) < 0 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact left_few h
  have hm := count_many (left_admissible h) hd ht h.pos (left_many h)
    (fun n => 2*targets α n) (by
      intro n
      push_cast
      exact mul_le_mul_of_nonneg_left (targets_le α n) (by norm_num))
  filter_upwards [hm.eventually_const_le (sub_lt_self 1 hε)] with n hn
  exact hn.trans (prob_mono (weights_nonneg _ _ _) fun _ hs => Or.inr hs)

private lemma right_supply (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-3*ε ≤ prob (weights D (rightShift α) n) (Upper D α) := by
  have hr := right_admissible h
  have hd := h.degree.trans (Nat.le_succ _)
  filter_upwards [(count_rare hr hd (right_cap h)).eventually_le_const hε,
    (count_upper hr h.degree (right_degree h)).eventually_le_const hε,
    (count_upper hr le_rfl (fourth_gap h).1).eventually_le_const hε] with n hx hy hz
  have hb := complement_bound (weights_nonneg D (rightShift α) n) (weights_sum _ _ _)
    (fun S => ¬ hubs (D+1) 1 S)
    (fun S => (supply (host S) D:ℝ) ≤ (n:ℝ)^(7*α/4))
    (fun S => (supply (host S) 4:ℝ) ≤ (n:ℝ)^fourth D α)
  simp only [not_not,not_le] at hb
  exact le_trans (by linarith only [hx,hy,hz]) hb

lemma left_prefix (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-2*ε ≤ prob uniformOrder (Left (n:=n) D α) := by
  filter_upwards [left_supply h hε,(left_admissible h).deviation hε] with n he hd
  have hb := prefix_bound D (leftShift D α) (location D (leftShift D α) n)
    (lower (n:=n) D (targets α n))
  unfold Left
  linarith only [he,hd,hb]

lemma right_prefix (h : Bounds D α) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-4*ε ≤ prob uniformOrder (Right (n:=n) D α) := by
  filter_upwards [right_supply h hε,(right_admissible h).deviation hε] with n he hd
  have hb := prefix_bound D (rightShift α) (location D (rightShift α) n) (Upper (n:=n) D α)
  unfold Right
  linarith only [he,hd,hb]

lemma regular_of_scale (h : Bounds D α) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ)
    (hs : Tendsto (fun n => prob uniformOrder (Scale (n:=n) D α δ)) atTop (𝓝 1)) :
    Tendsto (fun n => prob uniformOrder (All (n:=n) D α δ)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let ε := (1-z)/8
    have hε : 0 < ε := by unfold ε;linarith only [hz]
    filter_upwards [left_prefix h hε,right_prefix h hε,hs.eventually_const_le (sub_lt_self 1 hε),
      simultaneous h hδ hδ' hα] with n hl hu hs he
    have hb := complement_bound uniform_nonneg (uniform_sum _)
      (Left (n:=n) D α) (Right D α) (Scale D α δ)
    rw [prob_not (uniform_sum _),prob_not (uniform_sum _),prob_not (uniform_sum _)] at hb
    refine lt_of_lt_of_le ?_ (hb.trans (prob_mono uniform_nonneg
      (fun π h => he π h.1 h.2.1 h.2.2)))
    have ht : z < 1-7*ε := by unfold ε;linarith only [hz]
    linarith only [hl,hu,hs,ht]
  intro z hz
  exact Eventually.of_forall fun _ => (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hz

end

end CliqueSubdivisions.GrowingPivot.Bracket.Window
