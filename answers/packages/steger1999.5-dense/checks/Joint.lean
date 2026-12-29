import EdgeOrders.Model
import EdgeOrders.Terminal
import EdgeOrders.Lines
import EdgeOrders.Sampler
import RankTilt.Displacement
import RankTilt.Likelihood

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

end RegularOrders

#print axioms RegularOrders.graphPins
#print axioms RegularOrders.graphTail
#print axioms RegularOrders.graphFloor
#print axioms RegularOrders.graphEstimate
#print axioms RegularOrders.lawFromLocal
#print axioms RegularOrders.individualFloor
#print axioms RegularOrders.lawFromPairs
