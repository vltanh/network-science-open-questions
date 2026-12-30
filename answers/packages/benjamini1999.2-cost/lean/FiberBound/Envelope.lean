module

public import FiberBound.Approximation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- Theorem 20 `thm:sharpEnvelope`.
The mixed construction approaches the lower curve at any interior abscissa. -/
theorem sharpEnvelope (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
      |a/S.card-x| < ε ∧ |b/S.card-x/(2-x)| < ε := by
  let δ := min ε (1-x)/8
  have hd : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hx')) (by norm_num)
  have hd1 : 6*δ < ε := by dsimp [δ]; linarith [min_le_left ε (1-x)]
  have hd2 : 6*δ < 1-x := by dsimp [δ]; linarith [min_le_right ε (1-x)]
  obtain ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,ha0,had,hp,ha',hb'⟩ :=
    Layer.quantitative x δ hx hx' hd n
  have hs0 : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have ha1 : a/S.card ≤ 1 := (div_le_one hs0).mpr had
  have ha2 : 0 ≤ a/S.card := by positivity
  have hr := Layer.rescale hs0 had hp
  have hu : a/S.card < x + 6*δ ∧ x/(2-x) - 2*δ < b/S.card := by
    rcases le_total (a/S.card) x with h|h
    · have hc := (Layer.compare ha2 h hx'.le).2
      constructor <;> linarith
    · have hc := (Layer.compare hx.le h ha1).1
      constructor <;> linarith
  refine ⟨V,G,v,g,R,e,S,a,b,he,hs,ha,hb,(div_lt_one hs0).mp (by linarith),?_,?_⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

/-- Corollary 22 `cor:sharpDiscrepancy`.
The normalized discrepancy approaches its universal upper bound. -/
theorem sharpDiscrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧
      (3-2*Real.sqrt 2-ε)*S.card < a-b := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : 0 < 2-Real.sqrt 2 := by nlinarith
  have hx' : 2-Real.sqrt 2 < 1 := by nlinarith
  obtain ⟨V,G,v,g,R,e,S,a,b,he,hd,ha,hb,had,hu,hw⟩ :=
    sharpEnvelope _ (ε/3) hx hx' (by positivity) 0
  have hd' : (0:ℝ) < S.card := by exact_mod_cast hd
  have hz : (2-Real.sqrt 2)/(2-(2-Real.sqrt 2)) = Real.sqrt 2-1 := by
    rw [sub_sub_cancel,div_eq_iff hs.ne']
    nlinarith
  rw [abs_lt] at hu
  rw [hz,abs_lt] at hw
  obtain ⟨t,ht,ht0⟩ := he.positive_score (card_pos.mp hd)
  refine ⟨V,G,v,g,R,e,S,a,b,he,ha,hb,ht0.trans_le (ha.1 ht),had,?_⟩
  rw [← lt_div_iff₀ hd',sub_div]
  linarith

end FiberBound
