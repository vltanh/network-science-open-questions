module

public import CliqueSubdivisions.PivotBracket

/-! Use random prefixes at positive times on either side of a likely first
arrival. A union bound then applies the weighted search estimate. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest

variable {n D b k R : ℕ} {t a c ε : ℝ}

lemma complement_bound {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (A B C : Ω → Prop) :
    1 - prob w (fun x => ¬ A x) - prob w (fun x => ¬ B x) - prob w (fun x => ¬ C x) ≤
      prob w (fun x => A x ∧ B x ∧ C x) := by
  have h₁ := prob_add (A := A) (B := fun x => A x ∧ B x) (C := fun x => ¬ B x) hw
    (fun _ ha hn hb => hn ⟨ha,hb⟩)
  have h₂ := prob_add (A := fun x => A x ∧ B x) (B := fun x => A x ∧ B x ∧ C x)
    (C := fun x => ¬ C x) hw (fun _ ⟨ha,hb⟩ hn hc => hn ⟨ha,hb,hc⟩)
  rw [prob_not hs A]
  linarith only [h₁,h₂]

lemma prefix_observe (D : ℕ) (t : ℝ) (E : EdgeSet n → Prop) :
    prob (independent (edgeProb n D t)) E ≤
      prob uniformOrder (observe D t E) + prob (independent (edgeProb n D t))
        (fun S : EdgeSet n => t/2 ≤ |rescaled n D S.card - t|) := by
  rw [random_prefix]
  have h := mixture_le (edge_nonneg n D t)
    (fun S : EdgeSet n => t/2 ≤ |rescaled n D S.card - t|)
    (fun S => prob uniformOrder (fun π => E (reveal π S.card)))
    (fun _ => prob uniformOrder (observe D t E))
    (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
    (fun _ => prob_nonneg uniform_nonneg _) (fun S hs => prob_mono uniform_nonneg
      (fun π he => ⟨S.card,lt_of_not_ge hs,he⟩))
  rw [← sum_mul,independent_sum,one_mul] at h
  exact h

lemma deviation (hD : 4 ≤ D) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, prob (independent (edgeProb n D t))
      (fun S : EdgeSet n => t/2 ≤ |rescaled n D S.card - t|) ≤ ε := by
  have h := (clock_concentration D hD t ht).div_const ((t/2)^2)
  rw [zero_div] at h
  filter_upwards [h.eventually_lt_const hε] with n hn
  exact (prob_sq_bound (edge_nonneg n D t) (fun S => rescaled n D S.card - t) (half_pos ht)).trans hn.le

lemma early_observe (hD : 4 ≤ D) (R : ℕ) (ha : 0 < a) (hε : 0 < ε)
    (hta : tail (intensity D a) b < ε) :
    ∀ᶠ n in atTop, 1-4*ε ≤ prob uniformOrder (observe (n := n) D a (early D R b a)) := by
  filter_upwards [box_high hD ha hε,lower_high hD R ha hε,
    (count_positive hD b ha).eventually_lt_const hta,deviation hD ha hε] with n hx hl hh he
  have h := complement_bound (edge_nonneg n D a) (independent_sum _ _)
    (Box D a) (lower D R) (fun S => ¬ hubs D b S)
  simp only [not_not] at h
  have hu := prefix_observe D a (early (n := n) D R b a)
  unfold early at hu ⊢
  linarith only [h,hu,hx,hl,hh,he]

lemma late_observe (hD : 4 ≤ D) (hc : 0 < c) (hε : 0 < ε)
    (htc : 1-ε < tail (intensity D c) b) :
    ∀ᶠ n in atTop, 1-4*ε ≤ prob uniformOrder (observe (n := n) D c (late D b c)) := by
  filter_upwards [box_high hD hc hε,
    (Arms.high_hub_limit hD hc (profiles hD)).eventually_lt_const hε,
    (count_positive hD b hc).eventually_const_lt htc,deviation hD hc hε] with n hx hl hh he
  have h := complement_bound (edge_nonneg n D c) (independent_sum _ _)
    (Box D c) (fun S => ¬ hubs (D+1) 1 S) (hubs D b)
  simp only [not_not,prob_not (independent_sum _ _) (hubs D b)] at h
  have hu := prefix_observe D c (late (n := n) D b c)
  unfold late at hu ⊢
  linarith only [h,hu,hx,hl,hh,he]

lemma capture (hD : 4 ≤ D) (hb : 0 < b) (R : ℕ) (hε : 0 < ε) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ k : ℕ, ∀ᶠ n in atTop,
      1-8*ε ≤ prob uniformOrder (covered D R b k (budget a c * factorD D n)
        (steps n D (a/2) (2*c))) := by
  have hl := ((tail_continuous D b).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨a,ha,hfa⟩ := (h₀.and (hl.eventually_lt_const
    (show tail (intensity D 0) b < ε by rw [tail_zero hD hb le_rfl];exact hε))).exists
  obtain ⟨c,hc,hfc⟩ := ((eventually_gt_atTop 0).and ((tail_atTop hD b).eventually_const_lt
    (show 1-ε < 1 by linarith only [hε]))).exists
  refine ⟨a,c,ha,hc,fun k => ?_⟩
  filter_upwards [eventually_gt_atTop 0,wide_eventually hD R k ha c,
    early_observe hD R ha hε hfa,late_observe hD hc hε hfc] with n hn hw hx hy
  have h := prob_add (A := observe D a (early (n := n) D R b a))
    (B := covered D R b k (budget a c * factorD D n) (steps n D (a/2) (2*c)))
    (C := fun π => ¬ observe D c (late D b c) π) uniform_nonneg
    (fun _ he hn' hl => hn' (bracket hn ha hc hw he hl))
  rw [prob_not (uniform_sum _)] at h
  linarith only [h,hx,hy]

lemma first_fixed {H : SimpleGraph (Fin R)}
    (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D) (hb : 0 < demand H D) :
    Tendsto (fun n => prob uniformOrder (success (n := n) H D)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let ε := (1-z)/10
    have hε : 0 < ε := by unfold ε;linarith
    obtain ⟨a,c,ha,hc,hh⟩ := capture hD hb R hε
    obtain ⟨k,hk,herr⟩ := fee_small H D (2*c) (budget a c) hε
    filter_upwards [eventually_gt_atTop 0,hh k] with n hn he
    have h₁ := window_le hH D k (budget a c * factorD D n) (steps n D (a/2) (2*c))
    have h₂ := window_charge hH hd hD hk hn (half_pos ha) (show 0 < 2*c by positivity)
      (budget_pos ha hc).le
    have h₃ : z < 1-9*ε := by unfold ε;linarith
    linarith only [h₁,h₂,h₃,herr,he]
  intro z hz
  exact Eventually.of_forall fun n => (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hz

end

end CliqueSubdivisions.Pivot
