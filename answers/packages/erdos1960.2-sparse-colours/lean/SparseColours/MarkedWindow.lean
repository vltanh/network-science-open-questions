module

public import SparseColours.Flux

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {q : ℕ} [NeZero q] {r m Γ : ℕ}
open Real (sqrt exp)
variable {β t : ℝ}

open Filter Topology

def bad (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ) (x : Graph V) :=
  if fluct β x ≤ t then 0 else success q r x

lemma bad_nn (x : Graph V) : 0 ≤ bad q r β t x := by
  unfold bad
  split
  · exact le_rfl
  exact success_nn _ _

lemma bad_step (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ)
    (hn : 2 ≤ Fintype.card V) {x : Graph V} (hx : x.card ≤ Γ*Fintype.card V) :
    risk q r x + avg (fun e => bad q r β (t+lip Γ) (e ::ₘ x)) ≤
      near q r β t x + bad q r β t x := by
  by_cases he : fluct β x ≤ t
  · rw [near,ite_eq_left he,bad,ite_eq_left he]
    have hh (e : Pair V) : bad q r β (t+lip Γ) (e ::ₘ x) = 0 := by
      have hf := (abs_le.mp (fluct_lip hn hx e β)).2
      rw [bad,ite_eq_left (by linarith only [hf,he])]
    simp only [hh,avg_zero,le_refl]
  rw [near,ite_eq_right he,bad,ite_eq_right he,zero_add]
  refine (add_le_add (risk_drop hn x) (avg_le
    (g:=fun e => success q r (e ::ₘ x)) ?_)).trans (by exact (sub_add_cancel _ _).le)
  intro e
  unfold bad
  split
  · exact success_nn _ _
  exact le_rfl

def adverse (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) (β : ℝ) (m : ℕ) (t : ℝ) :=
  draws (bad q r β t) m (0 : Graph V)

lemma bad_initial (q : ℕ) [NeZero q] (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hm : m ≤ Γ * Fintype.card V) (ht : 0 < t) :
    t * adverse V q r (refFlux V m) m t ≤ fluctSize Γ * sqrt (Fintype.card V) := by
  unfold adverse
  rw [← draws_mul]
  refine le_trans (draws_le ?_ _ _) (fluct_mean hn hm)
  intro x
  unfold bad
  split
  · rw [mul_zero]
    unfold fluct
    positivity
  · rename_i h
    exact (mul_le_of_le_one_right ht.le (success_le _ _)).trans (le_of_not_ge h)


def distinctCost (Γ : ℕ) := (penalty Γ)⁻¹

lemma distinct_pos (Γ : ℕ) : 0 < distinctCost Γ := inv_pos.mpr (Real.exp_pos _)

lemma proportion_range (hn : 2 ≤ Fintype.card V) (hm : m ≤ Γ*Fintype.card V)
    (hl : m ≤ lengthAll V) : distinctCost Γ ≤ proportion V m ∧ proportion V m ≤ 1 := by
  have hh : 1 ≤ penalty Γ * proportion V m := by
    rw [proportion,← mul_div_assoc,le_div_iff₀ (words_pos hn _),one_mul]
    exact birthday hn hm hl
  constructor
  · rwa [distinctCost,inv_le_iff_one_le_mul₀ (show 0 < penalty Γ from Real.exp_pos _),mul_comm]
  rw [proportion,div_le_one (words_pos hn _)]
  unfold allowed words
  exact_mod_cast Fintype.card_subtype_le _

def atom (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r m : ℕ) :=
  failureProb V q r (m+1) - failureProb V q r m

lemma risk_bounds (q : ℕ) [NeZero q] (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hm : m < Γ*Fintype.card V) (hl : m < lengthAll V) :
    distinctCost Γ * atom V q r m ≤ draws (risk q r) m (0 : Graph V) ∧
    draws (risk q r) m (0 : Graph V) ≤ atom V q r m := by
  have ha : 0 ≤ atom V q r m := sub_nonneg.mpr (failure_mono q V r (Nat.le_succ _))
  have hh := proportion_range hn (Nat.succ_le_of_lt hm) (Nat.succ_le_of_lt hl)
  rw [risk_prob q r hl]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 ha,mul_le_of_le_one_left ha hh.2⟩


lemma adverse_step (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ) (hn : 2 ≤ Fintype.card V)
    (hm : m < Γ*Fintype.card V) (hl : m < lengthAll V) :
    distinctCost Γ * atom V q r m + adverse V q r β (m+1) (t + lip Γ) ≤
      massNear V q r β m t + adverse V q r β m t := by
  refine (add_le_add (risk_bounds q r hn hm hl).1 le_rfl).trans ?_
  unfold massNear adverse
  rw [draws_succ (bad q r β (t+lip Γ)),← draws_add,← draws_add]
  exact by_length m fun x hx => bad_step q r β t hn (hx.le.trans hm.le)

lemma adverse_sum (q : ℕ) [NeZero q] (r : ℕ) (β t : ℝ) (hn : 2 ≤ Fintype.card V)
    {l k : ℕ} (hm : l+k ≤ Γ*Fintype.card V) (hl : l+k ≤ lengthAll V)
    {a : ℝ} (hw : ∀ i : ℕ, i < k → massNear V q r β (l+i) (t+lip Γ*i) ≤ a) :
    distinctCost Γ * (failureProb V q r (l+k)-failureProb V q r l) +
      adverse V q r β (l+k) (t+lip Γ*k) ≤ k*a + adverse V q r β l t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := ih (by omega) (by omega) (fun i hi => hw i (by omega))
    have he := adverse_step q r β (t+lip Γ*k) hn
      (show l+k < Γ*Fintype.card V by omega) (by omega)
    rw [atom] at he
    rw [Nat.cast_succ,← Nat.add_assoc,
      show t + lip Γ * (k+1:ℝ) = t+lip Γ*k+lip Γ by ring]
    linarith only [hh,he,hw k (by omega)]

def startSize (Γ : ℕ) := 8 * fluctSize Γ / distinctCost Γ

lemma start_cost (q : ℕ) [NeZero q] (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hm : m ≤ Γ*Fintype.card V) :
    adverse V q r (refFlux V m) m (startSize Γ * sqrt (Fintype.card V)) ≤
      distinctCost Γ / 8 := by
  have ht : 0 < startSize Γ := by
    have := distinct_pos Γ
    unfold startSize fluctSize
    positivity
  have hp := cast_pos hn
  apply le_of_mul_le_mul_left _ (show 0 < startSize Γ * sqrt (Fintype.card V) by positivity)
  refine (bad_initial q r hn hm (by positivity)).trans_eq ?_
  have := distinct_pos Γ
  unfold startSize
  field_simp


def baseFlux (Γ : ℕ) := exp (-(4*Γ:ℝ))/4

def seedMass (Γ : ℕ) (D : ℝ) := distinctCost Γ / (8*D)

def spread (Γ : ℕ) (D : ℝ) := startSize Γ + lip Γ * D

lemma start_pos (Γ : ℕ) : 0 < startSize Γ := by
  have := distinct_pos Γ
  unfold startSize fluctSize
  positivity

lemma lip_pos (Γ : ℕ) : 0 < lip Γ := by unfold lip; positivity

lemma flux_scale (hn : 4 ≤ Fintype.card V) (hm : m ≤ Γ*Fintype.card V)
    (hl : Fintype.card V ≤ 4*m) :
    baseFlux Γ * Fintype.card V ≤ refFlux V m := by
  have he : exp (-(4*Γ:ℝ)) ≤ decay V ^ m := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
    exact decay_bound hn hm
  have hs : (Fintype.card V:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hl
  rw [refFlux,baseFlux,mul_comm _ (decay _ ^ m),div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul he (by linarith) (by positivity) ((Real.exp_pos _).le.trans he)

lemma good_anchor (q : ℕ) [NeZero q] (r : ℕ) (hn : 4 ≤ Fintype.card V)
    {D : ℝ} (hD : 0 < D) {l k : ℕ}
    (hm : l+k ≤ Γ*Fintype.card V) (hl : l+k ≤ lengthAll V)
    (hs : Fintype.card V ≤ 4*l) (hk : (k:ℝ) ≤ D * sqrt (Fintype.card V))
    (hw : 1/2 ≤ failureProb V q r (l+k) - failureProb V q r l) :
    ∃ h : ℕ, l ≤ h ∧ h < l+k ∧ ∃ β t : ℝ, baseFlux Γ * Fintype.card V ≤ β ∧
      0 ≤ t ∧ t ≤ spread Γ D * sqrt (Fintype.card V) ∧
      seedMass Γ D / sqrt (Fintype.card V) ≤ massNear V q r β h t := by
  let n : ℝ := Fintype.card V
  have hn' : 2 ≤ Fintype.card V := by omega
  have hp : 0 < n := cast_pos hn'
  let t := startSize Γ * sqrt n
  let β := refFlux V l
  let w := seedMass Γ D / sqrt n
  have hd := distinct_pos Γ
  have hh : ∃ i : ℕ, i < k ∧ w ≤ massNear V q r β (l+i) (t+lip Γ*i) := by
    by_contra! hf
    have he := adverse_sum q r β t hn' hm hl (a:=w) (fun i hi => (hf i hi).le)
    have h₀ : 0 ≤ adverse V q r β (l+k) (t+lip Γ*k) := draws_nonneg (fun _ => bad_nn _) _ _
    have h₁ : adverse V q r β l t ≤ distinctCost Γ / 8 := start_cost q r hn' (by omega)
    have h₂ : (k:ℝ)*w ≤ distinctCost Γ / 8 := by
      have h' : 0 ≤ w := by unfold w seedMass; positivity
      refine (mul_le_mul_of_nonneg_right hk h').trans_eq ?_
      change D * sqrt n * (seedMass Γ D / sqrt n) = _
      unfold seedMass
      field_simp
    linarith only [hd,h₀,h₁,h₂,he,mul_le_mul_of_nonneg_left hw hd.le]
  obtain ⟨i,hi,hh⟩ := hh
  have ht := start_pos Γ
  have hu := lip_pos Γ
  refine ⟨l+i,by omega,by omega,β,t+lip Γ*i,flux_scale hn (by omega) hs,
    by unfold t; positivity,?_,hh⟩
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi.le
  unfold spread
  rw [add_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi'.trans hk) hu.le)

end SparseColours.Occ
