import EdgeOrders.InnerContact
import EdgeOrders.LastRank
import RankTilt.Exterior
import EdgeOrders.Model
import EdgeOrders.SiteMatrix
import RankTilt.SmoothLaw
import EdgeOrders.Terminal
import EdgeOrders.Lines
import EdgeOrders.Sampler
import EdgeOrders.GridDeficit
import RankTilt.Displacement
import RankTilt.Likelihood
import RankTilt.BulkLimit

/-!
Compose the graph and order estimates on the same finite space.
The orders here are bijections from ranks to the actual edges of the target.
-/

set_option autoImplicit false
open Finset EdgeOrders RankTilt
open scoped Classical
noncomputable section

namespace RegularOrders

variable {V : Type} [LinearOrder V] [Fintype V]

theorem rankWindows (m : ℕ) : windows m (ranks m) :=
  ⟨fun _ ht => ranks_card ht, ranks_mono _⟩

theorem graphInteraction (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    interactionModel (2*d*(d+1)) (siteH G) (siteDeficit G) (siteCharge G) :=
  graphModel G d hg hr

/-- The smooth exponent of an order of a fixed regular graph. -/
def exponent (G : Finset (V × V)) (r : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  orderGain G.card r (ranks G.card) (siteDeficit G) π

/-- Simultaneous prescribed-rank probabilities under the smooth tilt of a regular target. -/
theorem graphPins (G : Finset (V × V)) (d r : ℕ) (hg : simple G) (hr : regular G d)
    (hne : 0 < G.card) (hs : sparse G.card r (2*d*(d+1)))
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset (Fin G.card)) (a : Fin G.card → ↥G) :
    (∑ π ∈ assigned (fun σ : Fin G.card ≃ ↥G => σ) U a, tilted (exponent G r) b π) ≤
      pinFactor 200 G.card ^ U.card := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card) := ⟨⟨0,hne⟩⟩
  let _ : Nonempty ↥G := ⟨e ⟨0,hne⟩⟩
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have res := prescribedRanks (I := Fin G.card) (V := ↥G) G.card r (2*d*(d+1))
    (Fintype.card_fin _) (ranks G.card) (rankWindows _) (siteH G) (siteDeficit G) (siteCharge G)
    (graphInteraction G d hg hr) hs b hb U a
  have di : (fun a b : Fin G.card => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin G.card)) := Subsingleton.elim _ _
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  rw [di, dv] at res
  exact res

/-- Tail probability of the actual graph deficit under the same law. -/
theorem graphTail (G : Finset (V × V)) (d r : ℕ) (hg : simple G) (hr : regular G d)
    (hne : 0 < G.card) (hs : sparse G.card r (2*d*(d+1)))
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (t k : ℕ) (ht : t ≤ G.card) :
    (∑ π ∈ univ.filter (fun π : Fin G.card ≃ ↥G =>
        2*(t:ℝ)*k < blocked G (residualSet π t)), tilted (exponent G r) b π) ≤
      t * (2:ℝ)^t * (G.card * pinFactor 200 G.card) *
        ((2*d*(d+1) : ℕ) * pinFactor 200 G.card)^k := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card) := ⟨⟨0,hne⟩⟩
  let _ : Nonempty ↥G := ⟨e ⟨0,hne⟩⟩
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have res := highDeficit (I := Fin G.card) (V := ↥G) G.card r (2*d*(d+1))
    (Fintype.card_fin _) (ranks G.card) (rankWindows _) (siteH G) (siteDeficit G) (siteCharge G)
    (graphInteraction G d hg hr) hs b hb t k ht
  have di : (fun a b : Fin G.card => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin G.card)) := Subsingleton.elim _ _
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  rw [di, dv] at res
  exact res

theorem exponent_formula (G : Finset (V × V)) (r : ℕ) (π : Fin G.card ≃ ↥G) :
    exponent G r π = ∑ t ∈ Ioc r G.card,
      gain (blocked G (residualSet π t) / pairCount t) := by
  unfold exponent orderGain
  refine sum_congr rfl (fun t ht => ?_)
  rw [fraction, sites, card_map, ranks_card (mem_Ioc.mp ht).2]
  rfl

theorem gain_minorant (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (π : Fin G.card ≃ ↥G) {t : ℕ} (ht : t ∈ Ioc 0 G.card) :
    0 ≤ gain (blocked G (residualSet π t) / pairCount t) ∧
      gain (blocked G (residualSet π t) / pairCount t) ≤
        -Real.log (1 - blocked G (residualSet π t) / pairCount t) := by
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp ht
  have hs := residual_subset π t
  have hn : (residualSet π t).Nonempty := card_pos.mp (ht₁.trans_eq (residual_card π ht₂).symm)
  have hb := pairPartition G _ hg hs
  rw [residual_card π ht₂] at hb
  have hp := available_pos hg hs hn
  have h₁ : 0 ≤ blocked G (residualSet π t) :=
    (sum_nonneg (fun _ _ => ways_nonneg _ _)).trans (chargeBudget _ _ d hr hs).1
  have h₂ : 0 < pairCount t := by linarith
  have ha := gainBounds _ (div_nonneg h₁ h₂.le) ((div_lt_one h₂).mpr (by linarith))
  exact ⟨ha.1,ha.2.1⟩

/-- The smooth partition sum bounds the single-run probability from below. -/
theorem graphFloor (G : Finset (V × V)) (d r : ℕ) (hg : simple G) (hr : regular G d) :
    (d.factorial : ℝ) ^ Fintype.card V / pairings G.card *
      ((∑ π, Real.exp (exponent G r π)) / (G.card.factorial : ℝ)) ≤ finish G G := by
  rw [fullOrder G d hg hr, likelihoodOrders G _ hg rfl]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_nonneg (by positivity) (pairings_pos _).le)
  refine sum_le_sum (fun π _ => Real.exp_le_exp.mpr ?_)
  rw [exponent_formula]
  refine (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le r) (le_refl G.card))
    (fun t ht _ => (gain_minorant _ _ hg hr _ ht).1)).trans ?_
  exact sum_le_sum (fun t ht => (gain_minorant _ _ hg hr π ht).2)

/-- Mean forbidden proportion in a uniform order. -/
def z (m d t : ℕ) : ℝ := deficitMean m d t / pairCount t

def ratio (G : Finset (V × V)) (t : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  blocked G (residualSet π t) / pairCount t

def slope (m d : ℕ) : ℝ := ((d:ℝ)-1) / m

def wedges (m d : ℕ) : ℝ := m * ((d:ℝ)-1)

/-- Local estimates needed for the logarithm of the smooth partition function. -/
def estimates (G : Finset (V × V)) (d : ℕ) (V₀ R S : ℕ → ℝ) : Prop :=
  ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 G.card,
    mean (exponent G 0) b (fun π => (ratio G t π - z G.card d t)^2) ≤ V₀ t ∧
    |mean (exponent G 0) b (fluctuation (pairStat G t)) +
      b * slope G.card d * wedges G.card d * kernel G.card t| ≤ R t ∧
    |mean (exponent G 0) b (fluctuation (outerStat G t))| +
      |mean (exponent G 0) b (fluctuation (tripleStat G t))| ≤ S t

def centralTerm (m d : ℕ) : ℝ :=
  (∑ t ∈ Icc 1 m, gain (z m d t)) + slope m d ^ 2 * wedges m d * (1-1/(m:ℝ)^2)/24

def totalError (m d : ℕ) (V₀ R S : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Icc 1 m, stepError m t ((d:ℝ)-1) (slope m d) (wedges m d)
    (z m d t) (V₀ t) (R t) (S t)

def lower (m d n : ℕ) (V₀ R S : ℕ → ℝ) : ℝ :=
  (d.factorial:ℝ)^n / pairings m * Real.exp (centralTerm m d - totalError m d V₀ R S)

theorem z_le {m d t : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m) (hs : d^2 ≤ m)
    (ht : t ∈ Icc 1 m) : z m d t ≤ 3/4 := by
  by_cases h1 : t = 1
  · subst t
    norm_num [z, deficitMean, pairCount]
  have ht₀ : (2:ℝ) ≤ t := by
    exact_mod_cast (show 2 ≤ t from by have := (mem_Icc.mp ht).1; omega)
  have hm₀ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : 0 < (m:ℝ)-1 := by linarith
  have hm₂ : 0 < (m:ℝ)-2 := by linarith
  have hd₁ : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd₂ : (d:ℝ)^2 ≤ m := by exact_mod_cast hs
  have ht₁ : 0 < (t:ℝ)-1 := by linarith
  have he : 0 < pairCount t := by
    unfold pairCount
    exact mul_pos (by linarith) (by linarith)
  let y := (t:ℝ)*(t-1:ℝ)
  let ℓ := (d:ℝ)-1
  have hy : 0 ≤ y := by unfold y; positivity
  have hk : ((m:ℝ)-t)/(m-2:ℝ) ≤ 1 := (div_le_one hm₂).mpr (by linarith)
  rw [z,div_le_iff₀ he]
  calc
    _ = (ℓ + ℓ^2*(((m:ℝ)-t)/(m-2:ℝ))) * (y/(m-1:ℝ)) := by
      unfold deficitMean y ℓ
      field_simp
    _ ≤ (m:ℝ) * (y/(m-1:ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hy hm₁.le)
      have hh := mul_le_of_le_one_right (sq_nonneg ℓ) hk
      unfold ℓ at *
      nlinarith
    _ ≤ (3/2:ℝ) * y := by
      rw [← mul_div_assoc, div_le_iff₀ hm₁]
      linarith only [mul_le_mul_of_nonneg_right hm₀ hy]
    _ ≤ _ := by unfold y pairCount; nlinarith

theorem smoothFormula (G : Finset (V × V)) : smooth G.card (ratio G) = exponent G 0 := by
  funext π
  rw [exponent_formula, smooth]
  have hset : Icc 1 G.card = Ioc 0 G.card := by
    ext t
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hset]
  rfl

theorem fluctuationFormula (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (t : ℕ) (ht : t ∈ Icc 1 G.card) (π : Fin G.card ≃ ↥G) :
    pairCount t * (ratio G t π - z G.card d t) =
      (1-2*((d:ℝ)-1)*((t:ℝ)/G.card))*fluctuation (pairStat G t) π +
      (1-(t:ℝ)/G.card)*fluctuation (outerStat G t) π - fluctuation (tripleStat G t) π := by
  have h₁ : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Icc.mp ht).1
  have hp : 0 < pairCount t := by
    unfold pairCount
    exact mul_pos (by linarith) (by linarith)
  rw [ratio, z, ← sub_div, mul_div_cancel₀ _ hp.ne']
  exact centeredDeficit _ _ _ hg hr hm (mem_Icc.mp ht).2 π

theorem graphEstimate (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hd : 1 ≤ d) (hm : 3 ≤ G.card) (hs : d^2 ≤ G.card)
    (V₀ R S : ℕ → ℝ) (h : estimates G d V₀ R S) :
    |Real.log ((∑ π, Real.exp (exponent G 0 π)) / G.card.factorial) - centralTerm G.card d| ≤
      totalError G.card d V₀ R S := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have hp : 1 ≤ G.card := by omega
  have hx := normalizer G.card hp ((d:ℝ)-1) (slope G.card d) (wedges G.card d)
    (ratio G) (fun t => fluctuation (pairStat G t)) (fun t => fluctuation (outerStat G t))
    (fun t => fluctuation (tripleStat G t)) (z G.card d) V₀ R S
    (fun _ ht => z_le hd hm hs ht) (fluctuationFormula G d hg hr hm)
    (by rw [smoothFormula]; exact fun b hb t ht => (h b hb t ht).1)
    (by rw [smoothFormula]; exact fun b hb t ht => (h b hb t ht).2.1)
    (by rw [smoothFormula]; exact fun b hb t ht => (h b hb t ht).2.2)
  rw [smoothFormula, Fintype.card_equiv e, Fintype.card_fin] at hx
  exact hx

theorem graphLower (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hd : 1 ≤ d) (hm : 3 ≤ G.card) (hs : d^2 ≤ G.card)
    (V₀ R S : ℕ → ℝ) (h : estimates G d V₀ R S) :
    lower G.card d (Fintype.card V) V₀ R S ≤ finish G G := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have h₁ := (abs_le.mp (graphEstimate G d hg hr hd hm hs V₀ R S h)).1
  have h₂ : 0 < (∑ π, Real.exp (exponent G 0 π)) / (G.card.factorial:ℝ) :=
    div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact le_trans (mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le h₂).mp (by linarith))
      (div_nonneg (by positivity) (pairings_pos _).le))
    (graphFloor G d 0 hg hr)

/-- A finite estimate for every event after restarts, conditional only on the
local variance and mean estimates for the tilted orders. -/
theorem lawFromLocal (T : Finset (Finset (V × V))) (m d : ℕ)
    (hd : 1 ≤ d) (hm : 3 ≤ m) (hs : d^2 ≤ m)
    (V₀ R S : ℕ → ℝ) (ht : T.Nonempty)
    (h : ∀ G ∈ T, simple G ∧ regular G d ∧ G.card = m ∧ estimates G d V₀ R S)
    (B : Finset (Finset (V × V))) (hb : B ⊆ T) :
    (T.card : ℝ) * lower m d (Fintype.card V) V₀ R S ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤
      1 - (T.card : ℝ) * lower m d (Fintype.card V) V₀ R S := by
  have hc : 0 < (T.card:ℝ) * lower m d (Fintype.card V) V₀ R S := by
    have hp := pairings_pos m
    have hT : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
    have hf : 0 < (d.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold lower
    positivity
  refine samplerRestart T d _ ht hc (fun G hG => ⟨(h G hG).1,(h G hG).2.1⟩) ?_ B hb
  intro G hG
  obtain ⟨hg,hr,he,hl⟩ := h G hG
  subst m
  exact mul_le_mul_of_nonneg_left (graphLower _ _ hg hr hd hm hs _ _ _ hl) (Nat.cast_nonneg _)

omit [Fintype V] in
/-- The line graph of a regular target has the required split for pair tilting. -/
theorem graphSplit (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    pairSplit (d-1) (lineSites G) (leftSites G) (rightSites G) := by
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  unfold pairSplit tie
  rw [dv]
  exact lineModel G d hg hr

theorem graphRatio (G : Finset (V × V)) (hg : simple G) (t : ℕ) :
    obstructionRatio (lineSites G) (leftSites G) (rightSites G) t = ratio G t := by
  funext π
  have hx (i : ↥G) : present π t i = live π t i.val := by
    simp only [present,alive,live,residual_mem]
  unfold obstructionRatio obstruction livePairs ratio pairCount
  simp only [hx]
  exact congrArg (· / (t*(2*(t:ℝ)-1))) (lineDeficit G t hg π)

theorem graphMean (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (t : ℕ) (ht : t ≤ G.card) (F : (Fin G.card ≃ ↥G) → ℝ) :
    mean F 0 (ratio G t) = z G.card d t := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  unfold ratio
  rw [z, ← uniformDeficit G d t hg hr hm ht, mean_div, mean_zero,
    Fintype.card_equiv e,Fintype.card_fin,orderMean]

theorem graphRatio_lt (G : Finset (V × V)) (hg : simple G) {t : ℕ}
    (ht : t ∈ Ioc 0 G.card) (π : Fin G.card ≃ ↥G) : ratio G t π < 1 := by
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp ht
  have hs := residual_subset π t
  have hn : (residualSet π t).Nonempty := card_pos.mp (ht₁.trans_eq (residual_card π ht₂).symm)
  have hb := pairPartition G _ hg hs
  rw [residual_card π ht₂] at hb
  have hp := available_pos hg hs hn
  have h₁ : (1:ℝ) ≤ t := Nat.one_le_cast.mpr ht₁
  have h₂ : 0 < pairCount t := by
    unfold pairCount
    exact mul_pos (by linarith) (by linarith)
  exact (div_lt_one h₂).mpr (by linarith)

/-- Lower bound on the one-run probability of an individual target. -/
def pairFloor (m d n : ℕ) : ℝ :=
  (d.factorial : ℝ)^n / pairings m * Real.exp
    ((∑ t ∈ Ioc 0 m, -Real.log (1-z m d t)) + pairCorrection m (d-1))

/-- The lower bound has only numerical hypotheses apart from simplicity and regularity. -/
theorem individualFloor (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : d^2 ≤ G.card) (hc : pairRegime G.card (2*(d-1)) (((d-1:ℕ):ℝ)/G.card)) :
    pairFloor G.card d (Fintype.card V) ≤ finish G G := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have hd : 1 ≤ d := by have := hc.2.1; omega
  have hm : 3 ≤ G.card := by have := hc.1; omega
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  have ha := pairLaw (graphSplit G d hg hr) hc (z G.card d)
  rw [dv] at ha
  specialize ha
    (fun t ht => by
      rw [graphRatio G hg]
      exact ⟨z_le hd hm hs (mem_Icc.mpr (mem_Ioc.mp ht)),graphMean G d hg hr hm t
        (mem_Ioc.mp ht).2 _⟩)
    (fun t ht => by rw [graphRatio G hg]; exact graphRatio_lt G hg ht)
  simp only [graphRatio G hg,Fintype.card_equiv e,Fintype.card_fin] at ha
  rw [fullOrder G d hg hr, likelihoodOrders G _ hg rfl]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (pairings_pos _).le)
  apply (Real.le_log_iff_exp_le _).mp ha
  exact div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem regime (m d : ℕ) (hm : 0 < m) (hd : 2 ≤ d)
    (hs : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m) :
    d^2 ≤ m ∧ pairRegime m (2*(d-1)) (((d-1:ℕ):ℝ)/m) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hl : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hg := (le_mul_of_one_le_right (show 0 ≤ 200*((d:ℝ)-1)^2 by positivity)
    (harmonic_one hm)).trans hs
  have hk : (d:ℝ)^2 ≤ m := by nlinarith
  have hm' : (20:ℝ) ≤ m := by nlinarith
  refine ⟨by exact_mod_cast hk,by exact_mod_cast hm',by omega,by positivity,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  field_simp
  linarith

/-- Success mass and uniform event error for every nonempty regular target family. -/
theorem lawFromPairs (T : Finset (Finset (V × V))) (m d : ℕ)
    (he : Fintype.card V * d = 2*m) (hm : 0 < m) (hd : 2 ≤ d)
    (hs : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m) (ht : T.Nonempty)
    (h : ∀ G ∈ T, simple G ∧ regular G d)
    (B : Finset (Finset (V × V))) (hb : B ⊆ T) :
    let c := (T.card : ℝ) * pairFloor m d (Fintype.card V)
    c ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤ 1-c := by
  have hc : 0 < (T.card:ℝ) * pairFloor m d (Fintype.card V) := by
    have hp := pairings_pos m
    have hT : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
    have hf : 0 < (d.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold pairFloor
    positivity
  refine samplerRestart T d _ ht hc h ?_ B hb
  intro G hG
  obtain ⟨hg,hr⟩ := h G hG
  have hs' : Fintype.card V * d = 2*G.card := by exact_mod_cast handshaking hg hr
  have hh : m = G.card := by omega
  subst m
  obtain ⟨hl,hu⟩ := regime _ _ hm hd hs
  exact mul_le_mul_of_nonneg_left (individualFloor _ _ hg hr hl hu) (Nat.cast_nonneg _)

open Filter Topology

/-- All labelled simple regular graphs on the fixed vertex set. -/
def targets (n d : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  univ.filter (fun G => simple G ∧ regular G d)

/-- Success probability in a single run. -/
def successMass (n d : ℕ) : ℝ := ∑ G ∈ targets n d, finish G G

/-- Largest absolute error over all events after restarting until success. -/
def variation (n d : ℕ) : ℝ :=
  (targets n d).powerset.sup' (powerset_nonempty _) fun B =>
    |(∑ G ∈ B, finish G G) / successMass n d - B.card / ((targets n d).card : ℝ)|

/-- The regular case of the enumeration formula of Liebenau and Wormald. -/
def regularEnumeration (n d m : ℕ → ℕ) : Prop :=
  Tendsto (fun k => ((targets (n k) (d k)).card : ℝ) / regularCount (n k) (d k) (m k))
    atTop (𝓝 1)

theorem target_mem {n d : ℕ} {G : Finset (Fin n × Fin n)} :
    G ∈ targets n d ↔ simple G ∧ regular G d := by simp [targets]

theorem target_card {n d m : ℕ} (he : n*d = 2*m)
    {G : Finset (Fin n × Fin n)} (hg : simple G) (hr : regular G d) : G.card = m := by
  have h : Fintype.card (Fin n) * d = 2*G.card := by exact_mod_cast handshaking hg hr
  rw [Fintype.card_fin] at h
  omega

theorem counting_pos {n d m : ℕ} (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    0 < regularCount n d m := by
  have h := (gridScale n d m hd hs he).1
  unfold regularScale at h
  by_contra! h₀
  exact (not_le.mpr h) (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h₀ (by positivity)) (pairings_pos _).le)

theorem pair_floor_numerical {n d m : ℕ} (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    Real.exp (-bulkError n d m) ≤ regularCount n d m * pairFloor m d n := by
  have hc := pairCorrectionBound n d m hd hs he
  have hg := (abs_le.mp (gridDeficit n d m hd hs he)).1
  have hp := (gridScale n d m (by omega) hs he).1
  have h₁ : -bulkError n d m ≤
      Real.log (regularScale n d m) + (meanLog m d + pairCorrection m (d-1)) := by
    unfold harmonicTail at hc
    dsimp only at hc
    linarith
  have hf := Real.exp_le_exp.mpr h₁
  rw [Real.exp_add,Real.exp_log hp,regularScale] at hf
  rw [pairFloor,←mul_assoc,←mul_div_assoc]
  exact hf

theorem constantFloor (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card ≤ finish G G := by
  have h := graphFloor G d G.card hg hr
  have hi (π : Fin G.card ≃ ↥G) : exponent G G.card π = 0 := by
    rw [exponent_formula,Ioc_self,sum_empty]
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  have hp : 0 < (G.card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simpa only [hi,Real.exp_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_equiv e,Fintype.card_fin,div_self hp.ne'] using h

theorem matchingFloor {n m : ℕ} (hn : 2 ≤ n) (he : n = 2*m)
    (G : Finset (Fin n × Fin n)) (hg : simple G) (hr : regular G 1) :
    Real.exp (-bulkError n 1 m) ≤ regularCount n 1 m * finish G G := by
  have he' : n*1 = 2*m := by simpa
  have hp := (gridScale n 1 m le_rfl hn he').1
  have hs := matchingScale n m hn he
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 1/(4*(n-1:ℝ)) ≤ 1/(n:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have h₁ : 1/(n:ℝ) ≤ bulkError n 1 m := by
    unfold bulkError
    dsimp only [Nat.cast_one]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
    apply le_add_of_le_of_nonneg
    · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    · positivity
  have h₂ := (Real.le_log_iff_exp_le hp).mp
    (show -bulkError n 1 m ≤ Real.log (regularScale n 1 m) by rw [neg_div] at hs; linarith)
  have h := constantFloor G 1 hg hr
  rw [target_card he' hg hr,Fintype.card_fin] at h
  apply h₂.trans
  rw [regularScale,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (counting_pos le_rfl hn he').le

theorem numericalFloor {n d m : ℕ} (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hr : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    Real.exp (-bulkError n d m) ≤ regularCount n d m * finish G G := by
  obtain ⟨hg,hg'⟩ := target_mem.mp hG
  rcases hd.eq_or_lt with rfl | hd'
  · exact matchingFloor hs (by simpa using he) G hg hg'
  have hc := counting_pos hd hs he
  have hf := pair_floor_numerical hd' hs he
  have hx := (target_card he hg hg').symm
  subst m
  have hm : 0 < G.card := by have := (Grid.size_bounds hd' hs he).1; omega
  obtain ⟨h₁,h₂⟩ := regime _ _ hm hd' hr
  have ha := individualFloor G d hg hg' h₁ h₂
  rw [Fintype.card_fin] at ha
  exact hf.trans (mul_le_mul_of_nonneg_left ha hc.le)

theorem scaledFloor {n d m : ℕ} (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hr : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    (targets n d).card / regularCount n d m * Real.exp (-bulkError n d m) ≤
      (targets n d).card * finish G G := by
  have hc := counting_pos hd hs he
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  have h := numericalFloor hd hs he hr G hG
  linear_combination ((targets n d).card:ℝ) * h

/-- Finite sampler comparison against the regular enumeration expression. -/
theorem finiteBulk (n d m : ℕ) (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hr : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m) (ht : (targets n d).Nonempty) :
    let r := Real.exp (-bulkError n d m)
    let c := (targets n d).card / regularCount n d m * r
    (∀ G ∈ targets n d, r ≤ regularCount n d m * finish G G) ∧
      c ≤ successMass n d ∧ variation n d ≤ 1-c := by
  have hc := counting_pos hd hs he
  have hp : 0 < ((targets n d).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
  have H := samplerRestart (targets n d) d
    ((targets n d).card / regularCount n d m * Real.exp (-bulkError n d m))
    ht (by positivity) (fun _ hG => target_mem.mp hG) (scaledFloor hd hs he hr)
  refine ⟨numericalFloor hd hs he hr,(H _ (Subset.refl _)).1,?_⟩
  exact sup'_le _ _ fun _ hB => (H _ (mem_powerset.mp hB)).2

theorem nonempty_of_ratio {n d m : ℕ}
    (h : 0 < (targets n d).card / regularCount n d m) :
    (targets n d).Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_div] at h
  exact lt_irrefl _ h

theorem variation_nonnegative (n d : ℕ) : 0 ≤ variation n d := by
  unfold variation
  exact le_sup'_of_le _ (empty_mem_powerset _) (abs_nonneg _)

theorem success_le (n d : ℕ) : successMass n d ≤ 1 :=
  successfulMass (targets n d) d (fun _ hG => target_mem.mp hG)

/-- A uniform log lower bound when d³/n² stays bounded, under regular graph enumeration. -/
theorem bulkThroughScale (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (C : ℝ) (hs : ∀ᶠ k in atTop, (d k:ℝ)^3/(n k:ℝ)^2 ≤ C)
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
      let c := Real.exp (-(1000000000000000000*(1+C)*((d k:ℝ)^3/(n k:ℝ)^2)+ε))
      let T := targets (n k) (d k)
      (∀ G ∈ T, c ≤ T.card * finish G G) ∧
        c ≤ successMass (n k) (d k) ∧ variation (n k) (d k) ≤ 1-c := by
  intro ε hε
  obtain ⟨h₀,h₁⟩ := bulkAtScale n d m hn hd C hs
  have h₂ : Real.exp (-(ε/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold regularEnumeration at hw
  filter_upwards [hd,h₀,h₁ (ε/2) (by linarith),hw.eventually_const_lt h₂]
    with k hd' hf hx he
  have ht := nonempty_of_ratio ((Real.exp_pos _).trans he)
  have hh := finiteBulk _ _ _ hd'.1 hf.1 hd'.2 hf.2 ht
  let c := Real.exp (-(1000000000000000000*(1+C)*((d k:ℝ)^3/(n k:ℝ)^2)+ε))
  have hb : c ≤ (targets (n k) (d k)).card / regularCount (n k) (d k) (m k) *
      Real.exp (-bulkError (n k) (d k) (m k)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right he.le (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨fun G hG => hb.trans (scaledFloor hd'.1 hf.1 hd'.2 hf.2 G hG),
    hb.trans hh.2.1,hh.2.2.trans (sub_le_sub_left hb 1)⟩

/-- One-run success and convergence in total variation under the regular enumeration formula. -/
theorem totalVariation (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (hs : Tendsto (fun k => (d k:ℝ)^3/(n k:ℝ)^2) atTop (𝓝 0))
    (hw : regularEnumeration n d m) :
    Tendsto (fun k => successMass (n k) (d k)) atTop (𝓝 1) ∧
      Tendsto (fun k => variation (n k) (d k)) atTop (𝓝 0) := by
  obtain ⟨h₀,h₁⟩ := bulkLimit n d m hn hd hs
  unfold regularEnumeration at hw
  let c (k : ℕ) := (targets (n k) (d k)).card / regularCount (n k) (d k) (m k) *
    Real.exp (-bulkError (n k) (d k) (m k))
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c,neg_zero,Real.exp_zero,one_mul] using hw.mul h₁.neg.rexp
  have hf : ∀ᶠ k in atTop, c k ≤ successMass (n k) (d k) ∧ variation (n k) (d k) ≤ 1-c k := by
    filter_upwards [hd,h₀,hw.eventually_const_lt zero_lt_one] with k hd' hg hp
    exact (finiteBulk _ _ _ hd'.1 hg.1 hd'.2 hg.2 (nonempty_of_ratio hp)).2
  have ht : Tendsto (fun k => 1-c k) atTop (𝓝 0) := by
    simpa only [sub_self] using hc.const_sub 1
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
      (hf.mono fun _ h => h.1) (.of_forall fun _ => success_le _ _),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => variation_nonnegative _ _) (hf.mono fun _ h => h.2)⟩

/-- Reference-scale smooth mass of a regular target. -/
def smoothMass {n : ℕ} (G : Finset (Fin n × Fin n)) (d k : ℕ) : ℝ :=
  regularScale n d G.card * orderMean (fun π : Fin G.card ≃ ↥G =>
    Real.exp (orderGain G.card k (ranks G.card) (siteDeficit G) π))

def gridLoss (n d m : ℕ) : ℝ :=
  let ρ := (d:ℝ)/(n-1:ℝ)
  200*ρ*(1+harmonicTail m 0)+10*d*ρ^2

theorem order_card {n d : ℕ} {G : Finset (Fin n × Fin n)} (hg : simple G)
    (hr : regular G d) : n*d = 2*G.card := by
  have he : Fintype.card (Fin n)*d = 2*G.card := by exact_mod_cast handshaking hg hr
  rwa [Fintype.card_fin] at he

theorem graphData {n d : ℕ} {G : Finset (Fin n × Fin n)} (hd : 2 ≤ d) (hs : 2*d ≤ n)
    (hg : simple G) (hr : regular G d) :
    smoothData G.card (d-1) (2*d*(d+1)) ((d:ℝ)/(n-1:ℝ)) (lineSites G) (siteH G)
      (leftSites G) (rightSites G) (siteDeficit G) (siteCharge G) (z G.card d) := by
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  have he := order_card hg hr
  have hm := Grid.shape hd hs
  have hJ := siteMatrix G
  refine ⟨?_,graphSplit G d hg hr,?_,graphInteraction G d hg hr,?_,hm.2.2.1.le,?_⟩
  · unfold liveUniform
    rw [dv]
    intro t ht g
    rw [Fintype.card_equiv e,Fintype.card_fin]
    exact subsetAverage G t ht g
  · unfold contactModel
    rw [dv]
    exact ⟨(graphInteraction G d hg hr).1,hJ.1,hJ.2⟩
  · intro t _ π
    have hx (i : ↥G) : present π t i = live π t i.val := by
      simp only [present,alive,live,residual_mem]
    unfold obstruction livePairs
    simp only [hx]
    exact (lineDeficit G t hg π).symm
  · intro t ht
    have hz := Grid.ratio_cap hd hs he ht
    refine ⟨hz.1,hz.2.trans hm.2.2.2,?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    exact independentDeficit n d G.card t hd hs he ht

theorem smooth_log {n d : ℕ} {G : Finset (Fin n × Fin n)}
    (hd : 1 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d) (k : ℕ) :
    Real.log (smoothMass G d k) = Real.log (regularScale n d G.card) +
      Real.log (orderMean (fun π => Real.exp (exponent G k π))) := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have hx : 0 < orderMean (fun π => Real.exp (exponent G k π)) :=
    div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact Real.log_mul (gridScale n d G.card hd hs (order_card hg hr)).1.ne' hx.ne'

theorem grid_log {n d : ℕ} {G : Finset (Fin n × Fin n)}
    (hd : 2 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d) :
    |Real.log (regularScale n d G.card) + meanLog G.card d +
      (d:ℝ)^2/(12*n)| ≤ gridLoss n d G.card :=
  gridDeficit n d _ hd hs (order_card hg hr)

/-- Finite smooth partition estimates under degree and rank conditions. -/
theorem graphSmooth {n d k r h : ℕ} {G : Finset (Fin n × Fin n)}
    {c u E : ℝ} (hd : 2 ≤ d) (hs : 2*d ≤ n)
    (hg : simple G) (hr : regular G d)
    (hx : smoothRegime G.card (d-1) (2*d*(d+1)) k r h c u E) :
    let S := smoothMass G d k
    let δ := gridLoss n d G.card
    S ≤ regularCount n d G.card * finish G G ∧
      -(d:ℝ)^2/(12*n)-δ-4*k ≤ Real.log S ∧
      Real.log S ≤ -(d:ℝ)^2/(12*n)+δ+
        smoothCorrection G.card (d-1) (2*d*(d+1)) k r h ((d:ℝ)/(n-1:ℝ)) c u E := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  have hG := graphData hd hs hg hr
  have he := order_card hg hr
  have hp := counting_pos (by omega) hs he
  have hu := smoothUpper hG hx
  rw [dv,Fintype.card_equiv e,Fintype.card_fin] at hu
  change Real.log (orderMean (fun π => Real.exp (exponent G k π))) ≤
    meanLog G.card d + _ at hu
  have hm : 3 ≤ G.card := by have := hx.pair.1; omega
  have hl := trimmedLower (hx.start.trans hx.tail.le) (ratio G) (z G.card d)
    (fun t ht => ⟨(hG.curve _ ht).1,(hG.curve _ ht).2.1,graphMean G d hg hr hm t
      (mem_Ioc.mp ht).2 _⟩)
  have hf (π : Fin G.card ≃ ↥G) : (∑ t ∈ Ioc k G.card, gain (ratio G t π)) =
      exponent G k π := (exponent_formula G k π).symm
  simp only [hf,Fintype.card_equiv e,Fintype.card_fin] at hl
  change meanLog G.card d - 4*k ≤
    Real.log (orderMean (fun π => Real.exp (exponent G k π))) at hl
  dsimp only
  constructor
  · have ht := graphFloor G d k hg hr
    rw [Fintype.card_fin] at ht
    have hh := mul_le_mul_of_nonneg_left ht hp.le
    rw [←mul_assoc,←mul_div_assoc (regularCount n d G.card)] at hh
    exact hh
  rw [neg_div,smooth_log (by omega) hs hg hr]
  have hw := abs_le.mp (grid_log hd hs hg hr)
  constructor <;> linarith

/-- Lower control of the smooth mass without an initial cutoff. -/
theorem graphSmoothFloor {n d : ℕ} {G : Finset (Fin n × Fin n)}
    (hd : 2 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d)
    (hx : 200*((d:ℝ)-1)^2 * harmonicTail G.card 0 ≤ G.card) :
    -bulkError n d G.card ≤ Real.log (smoothMass G d 0) := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  have hG := graphData hd hs hg hr
  have he := order_card hg hr
  have hm : 3 ≤ G.card := by have := (Grid.size_bounds hd hs he).1; omega
  obtain ⟨_,hc⟩ := regime _ _ (by omega) hd hx
  have hl := truncatedPairLaw hG.pairs hc (z G.card d)
  rw [dv] at hl
  specialize hl (fun t ht => by
    rw [graphRatio G hg]
    exact ⟨(hG.curve _ ht).2.1,graphMean G d hg hr hm t (mem_Ioc.mp ht).2 _⟩)
  have hf (π : Fin G.card ≃ ↥G) : (∑ t ∈ Ioc 0 G.card, gain (ratio G t π)) =
      exponent G 0 π := (exponent_formula G 0 π).symm
  simp only [graphRatio G hg,hf,Fintype.card_equiv e,Fintype.card_fin] at hl
  change meanLog G.card d + pairCorrection G.card (d-1) ≤
    Real.log (orderMean (fun π => Real.exp (exponent G 0 π))) at hl
  have h₁ := pairCorrectionBound n d _ hd hs he
  have h₂ := (abs_le.mp (gridDeficit n d _ hd hs he)).1
  unfold harmonicTail at h₁
  dsimp only at h₁
  rw [smooth_log (by omega) hs hg hr]
  linarith only [hl,h₁,h₂]

/-- Numerical hypotheses for terminal rank removal and the generating parameters. -/
def tailCondition (m d k j : ℕ) (L α γ δ τ : ℝ) (a b : ℕ → ℝ) : Prop :=
  let D := 2*d*(d+1)
  0 < m ∧ j ≤ m ∧ sparse m k D ∧ 1 ≤ L ∧ α ∈ Set.Ioc (0:ℝ) (1/2) ∧
  ∀ q ∈ Ioc j (min (4*D) m),
    moveRegime m D k q L α γ δ τ ∧ 0 < a q ∧ a q ≤ b q

/-- Upper multiplicative correction from the smooth law to the exact likelihood. -/
def pointPenalty (n d m k j : ℕ) (L α γ δ τ : ℝ) (a b : ℕ → ℝ) : ℝ :=
  let D := 2*d*(d+1)
  shortCost m D k j L α +
    ∑ q ∈ Ioc j (min (4*D) m),
      moveCost m D k q L α γ δ τ * terminalCost n d q L (a q) (b q)

theorem terminalGraph (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    terminalModel (2*d*(d+1)) (siteH G) (siteDeficit G) (siteCharge G) := by
  refine ⟨graphInteraction G d hg hr,?_,?_⟩
  · intro S
    have hx := pairPartition G _ hg (project_subset G S)
    have hy := remainingLower G _ hg (project_subset G S)
    rw [project_card] at hx hy
    unfold siteDeficit
    rw [pairCount] at hx
    linarith
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  rw [dv]
  exact innerCharge G hg

theorem logFormula (G : Finset (V × V)) (π : Fin G.card ≃ ↥G) {t : ℕ} (ht : t ≤ G.card) :
    stepLog (siteDeficit G) π t = pathLog G π t := by
  rw [stepLog,level_def _ _ ht]
  rfl

theorem capFormula (G : Finset (V × V)) (π : Fin G.card ≃ ↥G) (q : ℕ) (L : ℝ) :
    moderate (siteDeficit G) q L π ↔ EdgeOrders.capped G q L π :=
  forall_congr' fun t => forall_congr' fun ht => by rw [logFormula G π (mem_Ioc.mp ht).2]

theorem exteriorFormula (G : Finset (V × V)) (π : Fin G.card ≃ ↥G) (q : ℕ) (L : ℝ) :
    exteriorWeight (siteDeficit G) q L π = cappedWeight G q L π := by
  have hh := sum_congr (s₁:=Ioc q G.card) rfl (fun _ ht => logFormula G π (mem_Ioc.mp ht).2)
  rw [exteriorWeight,cappedWeight,capFormula,hh]

theorem largestRank {m D q : ℕ} {V : Type} [Fintype V] {H : V → Finset V}
    {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ} (hd : interactionModel D H Δ charge)
    (π : Fin m ≃ V) (hq : q ∈ Ioc 0 m) (h : 1/2 < level Δ π q) :
    q ≤ 4*D := by
  have hu := deficit_upper hd (sites (block m) π q)
  rw [sites_card (block_windows _) _ (mem_Ioc.mp hq).2] at hu
  have h₀ : (1:ℝ) ≤ q := Nat.one_le_cast.mpr (mem_Ioc.mp hq).1
  have hq' : 0 < (q:ℝ) := by linarith
  rw [level_def _ _ (mem_Ioc.mp hq).2,lt_div_iff₀ (by nlinarith)] at h
  have hh : (q:ℝ) ≤ 4*(D:ℝ) := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith
  exact_mod_cast hh

theorem endSplit {G : Finset (V × V)} {d j : ℕ} {L : ℝ}
    (hd : terminalModel (2*d*(d+1)) (siteH G) (siteDeficit G) (siteCharge G))
    (hL : 1 ≤ L) (π : Fin G.card ≃ ↥G) :
    Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) ≤
      (if moderate (siteDeficit G) j L π then
        Real.exp (∑ t ∈ Ioc 0 G.card, stepLog (siteDeficit G) π t) else 0) +
      ∑ q ∈ Ioc j (min (4*(2*d*(d+1))) G.card), if L < pathLog G π q ∧
          EdgeOrders.capped G q L π then Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0 := by
  let w (q : ℕ) := if L < pathLog G π q ∧ EdgeOrders.capped G q L π then
      Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0
  have hn (q : ℕ) : 0 ≤ w q := by unfold w; split <;> positivity
  by_cases hm : moderate (siteDeficit G) j L π
  · rw [ite_eq_left hm,sum_congr (s₁:=Ioc 0 G.card) rfl
      (fun _ ht => logFormula G π (mem_Ioc.mp ht).2)]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => hn q)
  rw [ite_eq_right hm,zero_add]
  obtain ⟨q,hq,hx,hc⟩ := split_moderate j (siteDeficit G) L π hm
  have hi := Ioc_subset_Ioc (Nat.zero_le j) le_rfl hq
  have ht := largestRank hd.model π hi (log_high hd π hi hL hx)
  rw [logFormula _ _ (mem_Ioc.mp hq).2] at hx
  have he := And.intro hx ((capFormula _ _ _ _).mp hc)
  have hq' := mem_Ioc.mp hq
  refine le_trans ?_ (single_le_sum (f:=w) (fun q _ => hn q) (mem_Ioc.mpr
    ⟨hq'.1,le_min ht hq'.2⟩))
  unfold w
  rw [ite_eq_left he]

theorem move_nonnegative {m D k q : ℕ} {L α γ δ τ : ℝ}
    (hs : moveRegime m D k q L α γ δ τ) : 0 ≤ moveCost m D k q L α γ δ τ := by
  have hi := innerProduct_pos m q
  have hv := zero_le_one.trans (visitCost_one m D L α)
  have ht := sub_nonneg.mpr hs.loss.2.le
  unfold moveCost
  positivity

theorem graphEnd {n d k q : ℕ} {G : Finset (Fin n × Fin n)}
    {L α γ δ τ a b : ℝ} (hg : simple G) (hr : regular G d)
    (hs : moveRegime G.card (2*d*(d+1)) k q L α γ δ τ) (ha : 0 < a) (hb : a ≤ b) :
    (∑ π : Fin G.card ≃ ↥G, if L < pathLog G π q ∧ EdgeOrders.capped G q L π then
      Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0) ≤
      partition (exponent G k) 1 *
        (moveCost G.card (2*d*(d+1)) k q L α γ δ τ * terminalCost n d q L a b) := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  rw [←mul_assoc]
  refine (endContribution G d q L a b _ hg hr (mem_Ioc.mpr ⟨hs.start,hs.stop⟩) ha hb
    (mul_nonneg (partition_pos (exponent G k) 1).le (move_nonnegative hs)) ?_).trans_eq
    (by rw [Fintype.card_fin])
  intro I hi
  have h := exteriorFiber (terminalGraph G d hg hr) hs I hi
  rw [dv] at h
  simp_rw [exteriorFormula] at h
  exact h

theorem graphTailBound {n d k j : ℕ} {G : Finset (Fin n × Fin n)}
    {L α γ δ τ : ℝ} {a b : ℕ → ℝ}
    (hg : simple G) (hr : regular G d)
    (h : tailCondition G.card d k j L α γ δ τ a b) :
    likelihood G G ≤ partition (exponent G k) 1 *
      pointPenalty n d G.card k j L α γ δ τ a b := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have dv : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  obtain ⟨hm,hj,hs,hL,hα,he⟩ := h
  have hd := terminalGraph G d hg hr
  have h₁ := shortOrders hd hs hm hj hL hα
  rw [dv] at h₁
  have hw := sum_le_sum (s:=univ) fun π _ => endSplit (j:=j) hd hL π
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=Ioc _ _)] at hw
  rw [likelihoodOrders _ _ hg rfl]
  refine hw.trans ?_
  dsimp only [pointPenalty]
  rw [mul_add (partition _ _),mul_sum]
  refine add_le_add h₁ (sum_le_sum fun q hq => ?_)
  obtain ⟨hr',ha,hb⟩ := he q hq
  exact graphEnd hg hr hr' ha hb

theorem partition_formula {G : Finset (V × V)} (k : ℕ) :
    orderMean (fun π => Real.exp (exponent G k π)) =
      partition (exponent G k) 1 / G.card.factorial := by
  simp only [orderMean,partition,one_mul]

/-- Pass from the smooth partition to the exact one-run mass. -/
theorem graphPenalty {n d k j : ℕ} {G : Finset (Fin n × Fin n)}
    {L α γ δ τ : ℝ} {a b : ℕ → ℝ}
    (hd : 1 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d)
    (h : tailCondition G.card d k j L α γ δ τ a b) :
    regularCount n d G.card * finish G G ≤
      smoothMass G d k * pointPenalty n d G.card k j L α γ δ τ a b := by
  have ht := graphTailBound hg hr h
  have hh := (gridScale n d G.card hd hs (order_card hg hr)).1
  have hn := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) G.card.factorial)) hh.le
  rw [fullOrder _ _ hg hr,Fintype.card_fin]
  change _ ≤ (regularScale n d G.card * orderMean (fun π => Real.exp (exponent G k π))) * _
  rw [partition_formula]
  convert hn using 1 <;> unfold regularScale <;> ring

theorem pointPenalty_nonnegative {n d m k j : ℕ} {L α γ δ τ : ℝ} {a b : ℕ → ℝ}
    (h : tailCondition m d k j L α γ δ τ a b) :
    0 ≤ pointPenalty n d m k j L α γ δ τ a b := by
  refine add_nonneg ?_ (sum_nonneg fun q hq => ?_)
  · unfold shortCost
    exact mul_nonneg (by positivity) (add_nonneg zero_le_one
      (sum_nonneg fun _ _ => by positivity))
  obtain ⟨hx,ha,hb⟩ := h.2.2.2.2.2 q hq
  refine mul_nonneg (move_nonnegative hx) ?_
  have hi := pairings_pos q
  have hj := zero_le_one.trans (degreeSeries_ge_one q ha)
  have hp := ha.trans_le hb
  have hh := zero_le_one.trans (degreeSeries_ge_one q hp)
  unfold terminalCost
  positivity

/-- A target-uniform bound with parameters depending only on the sizes. -/
theorem graphUpper {n d k r h j : ℕ} {G : Finset (Fin n × Fin n)}
    {c u E L α γ δ τ : ℝ} {a b : ℕ → ℝ}
    (hd : 2 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d)
    (hx : smoothRegime G.card (d-1) (2*d*(d+1)) k r h c u E)
    (hy : tailCondition G.card d k j L α γ δ τ a b) :
    regularCount n d G.card * finish G G ≤
      Real.exp (-(d:ℝ)^2/(12*n)+gridLoss n d G.card+
        smoothCorrection G.card (d-1) (2*d*(d+1)) k r h ((d:ℝ)/(n-1:ℝ)) c u E) *
      pointPenalty n d G.card k j L α γ δ τ a b := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have hh : 1 ≤ d := by omega
  have ht := (graphSmooth hd hs hg hr hx).2.2
  have hp : 0 < smoothMass G d k := mul_pos
    (gridScale n d G.card hh hs (order_card hg hr)).1
    (div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  exact (graphPenalty hh hs hg hr hy).trans (mul_le_mul_of_nonneg_right
    ((Real.log_le_iff_le_exp hp).mp ht) (pointPenalty_nonnegative hy))

end RegularOrders

#print axioms RegularOrders.graphPins
#print axioms RegularOrders.graphTail
#print axioms RegularOrders.graphFloor
#print axioms RegularOrders.graphEstimate
#print axioms RegularOrders.lawFromLocal
#print axioms RegularOrders.individualFloor
#print axioms RegularOrders.lawFromPairs
#print axioms RegularOrders.finiteBulk
#print axioms RegularOrders.bulkThroughScale
#print axioms RegularOrders.totalVariation
#print axioms RegularOrders.graphSmooth
#print axioms RegularOrders.graphSmoothFloor
#print axioms RegularOrders.graphPenalty
#print axioms RegularOrders.graphUpper
