module

public import FiberBound.Sampling
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

lemma discrepancy (a b d : ℝ) (ha : 0 < a) (had : a ≤ d)
    (hb : d*a/(2*d-a) ≤ b) :
    a/2 < b ∧ a-b ≤ (3-2*Real.sqrt 2)*d := by
  have hd : 0 < 2*d-a := by linarith
  constructor
  · refine lt_of_lt_of_le ?_ hb
    rw [lt_div_iff₀ hd]
    nlinarith
  · rw [sub_le_comm]
    refine le_trans ?_ hb
    rw [le_div_iff₀ hd]
    have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [sq_nonneg (a-(2-Real.sqrt 2)*d),congrArg (· * d^2) h]

/-- Theorem B `thm:universal`.
Universal comparison, ratio bound and normalized discrepancy bound. -/
theorem universal {G V : Type} [Group G] [Countable V] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧
      0 < a ∧ a ≤ S.card ∧ b ≤ a ∧ S.card * a / (2*S.card-a) ≤ b ∧
      a/2 < b ∧ a-b ≤ (3-2*Real.sqrt 2)*S.card := by
  obtain ⟨t,ht,ht0⟩ := he.positive_score hs
  obtain ⟨u,hu,hu0⟩ := translateBound R e S he hs t ht
  let a := sSup (finiteScores R)
  let b := sSup (lawScores R e)
  have ha : IsLUB (finiteScores R) a := isLUB_csSup ⟨_,ht⟩ ⟨_,he.score_le⟩
  have hb : IsLUB (lawScores R e) b := isLUB_csSup ⟨_,hu⟩ ⟨_,he.law_le ha.1⟩
  have ha0 : 0 < a := ht0.trans_le (ha.1 ht)
  have had : a ≤ S.card := ha.2 he.score_le
  have hd : 0 < (S.card:ℝ) := ha0.trans_le had
  have hb0 : 0 < b :=
    (div_pos (mul_pos hd ht0) (by linarith [he.score_le ht])).trans_le (hu0.trans (hb.1 hu))
  have hr : a ≤ 2*S.card*b / (S.card+b) := by
    apply ha.2
    intro x hx
    obtain ⟨y,hy,hy0⟩ := translateBound R e S he hs x hx
    have h := (div_le_iff₀ (by linarith [he.score_le hx])).mp (hy0.trans (hb.1 hy))
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hl : S.card * a / (2*S.card-a) ≤ b := by
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ (by positivity)] at hr
    nlinarith
  exact ⟨a,b,ha,hb,ha0,had,hb.2 (he.law_le ha.1),hl,discrepancy a b _ ha0 had hl⟩

end FiberBound
