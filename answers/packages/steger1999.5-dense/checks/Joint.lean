module

public import EdgeOrders.Points
public import EdgeOrders.LayoutCount
public import EdgeOrders.ConnectedClique
public import EdgeOrders.RootProfiles
public import EdgeOrders.CliqueProfiles
public import EdgeOrders.Growing
public import RankTilt.DegreeSample
public import RankTilt.RateErrors
public import EdgeOrders.Factorial
public import RankTilt.FarMoments
public import EdgeOrders.InnerContact
public import EdgeOrders.LastRank
public import RankTilt.Exterior
public import EdgeOrders.Model
public import EdgeOrders.SiteMatrix
public import RankTilt.SmoothLaw
public import EdgeOrders.Terminal
public import EdgeOrders.Lines
public import EdgeOrders.Sampler
public import EdgeOrders.GridDeficit
public import RankTilt.Displacement
public import RankTilt.Likelihood
public import RankTilt.BulkLimit

/-!
Compose the graph and order estimates on the same finite space.
The orders here are bijections from ranks to the actual edges of the target.
-/

@[expose] public section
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
    simp only [bulkError,Nat.cast_one]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
    apply le_add_of_le_of_nonneg
    · exact le_mul_of_one_le_right (by positivity : 0 ≤ (1:ℝ)/n)
        (le_add_of_nonneg_right (sq_nonneg (harmonicTail m 0)))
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

/-- Candidate generating parameters over all terminal sizes. -/
def admissible (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → 0 < f q ∧ f q ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)

/-- Finite envelope at a chosen generating parameter. -/
def envelope (n d m k j : ℕ) (s : ℝ) (f : ℕ → ℝ) : ℝ :=
  let D := 2*d*(d+1)
  shortCost m D k j (3*s) (1/s^5) +
    ∑ q ∈ Ioc j (min (4*D) m), Real.exp
      (3*s*k+q*(Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) (f q)+100/s))

theorem finite_series {z : ℝ} (q : ℕ) (hz : 0 < z) :
    Real.log (degreeSeries q z) ≤ Real.log (series 0 z) := by
  apply Real.log_le_log (zero_lt_one.trans_le (degreeSeries_ge_one _ hz))
  have hh := (coeffSum 0 z).summable.sum_le_tsum (range (q+1))
    (fun t _ => coeff_nonneg 0 hz.le t)
  rw [(coeffSum 0 z).tsum_eq,←Fin.sum_univ_eq_sum_range] at hh
  simpa only [coefficient,Nat.add_zero,degreeSeries,sq] using hh

theorem sizeCondition {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (f : ℕ → ℝ) (hf : admissible d f) :
    tailCondition m d k j (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2)
      (fun q => outerParameter n d (f q)) f := by
  obtain ⟨hj,hs,hr⟩ := terminalScales h
  refine ⟨h.mp,hj,hs,by linarith [h.so],h.fraction_small 5 (by decide),?_⟩
  intro q hq
  obtain ⟨hp,hh,_⟩ := h.outerParam (hf q (Nat.zero_lt_of_lt (mem_Ioc.mp hq).1)).1
  exact ⟨hr q hq,hp,hh⟩

theorem generatingRate {n d m k j q : ℕ} {s y b z : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hz : 0 < z) (hu : z ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)) :
    moveCost m (2*d*(d+1)) k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2) *
      terminalCost n d q (3*s) (outerParameter n d z) z ≤
      Real.exp (3*s*k+q*(Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) z+100/s)) := by
  have hq' := Nat.zero_lt_of_lt (mem_Ioc.mp hq).1
  have hq'' := (le_min_iff.mp (mem_Ioc.mp hq).2).2
  obtain ⟨ha,haz,h₁⟩ := terminalLoss h hq hz hu
  obtain ⟨hw,h₂⟩ := moveScale h hq (singularFactor q m hq'').2
  obtain ⟨ht,h₃⟩ := terminalLog n d m q (3*s) _ z h.positive h.shape h.nd hq' ha haz
  have h₄ := finite_series q hz
  have h₅ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) d)
  have h₆ := mul_le_mul_of_nonneg_left (finite_series q ha) (Nat.cast_nonneg (α:=ℝ) n)
  have he : q*(2/(2*(q:ℝ)/d)*Real.log (series 0 z)) = d*Real.log (series 0 z) := by
    have := h.dpos
    field_simp
  apply (Real.log_le_iff_le_exp (mul_pos hw ht)).mp
  rw [Real.log_mul hw.ne' ht.ne',rate]
  unfold spill at h₃
  have he' : q*(100/s) = q*(10/s)+90*(q:ℝ)/s := by ring
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,he,he']

/-- Generating-function bound on the full terminal correction. -/
theorem pointEnvelope {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (f : ℕ → ℝ) (hf : admissible d f) :
    pointPenalty n d m k j (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2)
      (fun q => outerParameter n d (f q)) f ≤ envelope n d m k j s f := by
  refine add_le_add_right (sum_le_sum fun q hq => ?_) _
  obtain ⟨hz,hu⟩ := hf q (Nat.zero_lt_of_lt (mem_Ioc.mp hq).1)
  exact generatingRate h hq hz hu

/-- A uniform upper bound through the square-root scale. -/
theorem rootUpper {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s) (f : ℕ → ℝ) (hf : admissible d f)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (10*bulkError n d m+10/s) * envelope n d m k j s f := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have hm := target_card h.shape hg hr
  subst m
  have hk := h.small_cut hs
  subst k
  obtain ⟨r,c,u,hx,hc⟩ := smoothRoot h hd hs
  have ht := sizeCondition h f hf
  exact (graphUpper hd h.half hg hr hx ht).trans
    (mul_le_mul (Real.exp_le_exp.mpr hc) (pointEnvelope h f hf)
      (pointPenalty_nonnegative ht) (Real.exp_pos _).le)

/-- A uniform upper bound at all sublinear degrees above the square-root scale. -/
theorem farUpper {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2) (f : ℕ → ℝ) (hf : admissible d f)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (b^20+y^8*((d:ℝ)^2/n)) * envelope n d m k j s f := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have hm := target_card h.shape hg hr
  subst m
  obtain ⟨r,E,hx,hc⟩ := smoothFar h hd hs
  have ht := sizeCondition h f hf
  exact (graphUpper hd h.half hg hr hx ht).trans
    (mul_le_mul (Real.exp_le_exp.mpr hc) (pointEnvelope h f hf)
      (pointPenalty_nonnegative ht) (Real.exp_pos _).le)

theorem stationaryBound {u θ : ℝ} (hθ : 0 < θ) (hu : 0 < u)
    (hc : 3*degreeMean u = 2*Real.log (series 0 u)) :
    ∃ z, 0 < z ∧ z ≤ θ*(θ+1) ∧ rate θ z ≤ -2*Real.log (multiplier u) := by
  obtain ⟨w,hw,hw'⟩ := meanSurjective hθ
  obtain ⟨z,hz,hz'⟩ := (variational _ hu hc).2.1 θ hθ
  rw [←hw'] at hz' ⊢
  exact ⟨w,hw,(degreeMeanBounds _ hw).2.2,(rateMinimum hw hz).trans hz'⟩

theorem stationaryChoice {d : ℕ} {u : ℝ} (hd : 1 ≤ d) (hu : 0 < u)
    (hc : 3*degreeMean u = 2*Real.log (series 0 u)) :
    ∃ f, admissible d f ∧ ∀ q : ℕ, 0 < q →
      rate (2*(q:ℝ)/d) (f q) ≤ -2*Real.log (multiplier u) := by
  have hh (q : ℕ) (hq : 0 < q) := stationaryBound (θ:=2*(q:ℝ)/d) (by positivity) hu hc
  let f (q : ℕ) := if h : 0 < q then (hh q h).choose else 1
  refine ⟨f,?_,?_⟩
  · intro q hq
    unfold f
    rw [dite_eq_left hq]
    exact ⟨(hh q hq).choose_spec.1,(hh q hq).choose_spec.2.1⟩
  intro q hq
  unfold f
  rw [dite_eq_left hq]
  exact (hh q hq).choose_spec.2.2

theorem shortEnvelope {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hs : (d:ℝ)^2/n ≤ s) (f : ℕ → ℝ)
    (hf : ∀ q : ℕ, 0 < q →
      Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) (f q)+100/s ≤ -(2/s)) :
    envelope n d m k j s f ≤ 1+4/s := by
  obtain ⟨hk,hh⟩ := (shortScale h).2 hs
  let D := 2*d*(d+1)
  let R := Ioc j (min (4*D) m)
  have hp := h.sp
  have hb := h.bp
  have hs' := h.sy.trans h.yb
  have ht : (∑ q ∈ R, Real.exp
      (3*s*k+q*(Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) (f q)+100/s))) ≤ 1/s := by
    have hv : R.card ≤ m := by unfold R; rw [Nat.card_Ioc]; omega
    have hw : (m:ℝ)*Real.exp (-2*b) ≤ 1/s := by
      have hx := Real.log_le_sub_one_of_pos hp
      rw [←Real.exp_log h.mpos,←Real.exp_add]
      apply (Real.le_log_iff_exp_le (one_div_pos.mpr hp)).mp
      rw [Real.log_div one_ne_zero hp.ne',Real.log_one]
      linarith [h.logm']
    refine le_trans ?_ hw
    calc
      _ ≤ ∑ _ ∈ R, Real.exp (-2*b) := by
        refine sum_le_sum fun q hq => Real.exp_le_exp.mpr ?_
        obtain ⟨hl,_⟩ := mem_Ioc.mp hq
        have hw' := mul_le_mul_of_nonneg_left (hf q (Nat.zero_lt_of_lt hl))
          (Nat.cast_nonneg (α:=ℝ) q)
        rw [hk,Nat.cast_zero,mul_zero,zero_add]
        refine hw'.trans ?_
        rw [mul_neg,←mul_div_assoc,neg_le_iff_add_nonneg]
        have he := h.b2.trans (Nat.cast_le.mpr hl.le)
        have he' : 2*b ≤ (q:ℝ)*2/s := (le_div_iff₀ hp).mpr (by nlinarith)
        linarith
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (Real.exp_pos _).le
  refine (add_le_add hh ht).trans ?_
  have h1 : 1/s ≤ 1 := (div_le_one hp).mpr h.so
  rw [show (4:ℝ)/s=4*(1/s) by ring]
  nlinarith [show 0 ≤ 1/s by positivity]

/-- A quantitative subcritical bound with explicit slack in the multiplier. -/
theorem finiteSubcritical {n d m k j : ℕ} {s y b u : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s)
    (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hx : Real.log ((d:ℝ)^2/n) + 102/s ≤ 2*Real.log (multiplier u))
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (10*bulkError n d m+10/s) * (1+4/s) := by
  obtain ⟨f,hf,hz⟩ := stationaryChoice h.positive hu hc
  refine (rootUpper h hd hs f hf G hG).trans (mul_le_mul_of_nonneg_left
    (shortEnvelope h hs f ?_) (Real.exp_pos _).le)
  intro q hq
  rw [show (102:ℝ)/s=100/s+2/s by ring] at hx
  linarith [hz q hq]

theorem matchingProbability {n m : ℕ} (he : n*1 = 2*m)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n 1) :
    finish G G = 1/pairings m := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  obtain ⟨hi,hu⟩ := lineModel G 1 hg hr
  have ha (u : ↥G) : lineSites G u = ∅ := card_eq_zero.mp (by simpa using hi.1 u)
  have hb (u : ↥G) : leftSites G u = ∅ := card_eq_zero.mp (by simpa using (hu u).1)
  have hx (π : Fin G.card ≃ ↥G) (t : ℕ) :
      siteDeficit G ((ranks G.card t).map π.toEmbedding) = 0 := by
    change blocked G (residualSet π t) = 0
    rw [←lineDeficit G t hg π]
    simp [ha,hb]
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  have hw : likelihood G G = (G.card.factorial:ℝ) := by
    rw [likelihoodOrders G _ hg rfl]
    simp [hx,Fintype.card_equiv e]
  rw [fullOrder _ _ hg hr,hw,div_self (by positivity : (G.card.factorial:ℝ) ≠ 0),
    target_card he hg hr]
  simp

theorem matchingUpper {n m : ℕ} (he : n*1 = 2*m)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n 1) :
    ((targets n 1).card:ℝ)*finish G G ≤ 1 := by
  calc
    _ = ∑ _ ∈ targets n 1, finish G G := by rw [sum_const,nsmul_eq_mul]
    _ = successMass n 1 := sum_congr rfl fun H hH => (matchingProbability he G hG).trans
      (matchingProbability he H hH).symm
    _ ≤ _ := success_le _ _

theorem rootSmall {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ i in atTop, (d i:ℝ) ≤ c*Real.sqrt (n i)) :
    (∀ᶠ i in atTop, (d i:ℝ)^2/n i ≤ c^2) ∧
    Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0) ∧
    Tendsto (fun i => (d i:ℝ)^3/(n i:ℝ)^2) atTop (𝓝 0) := by
  have hn' : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hp := hn'.eventually_gt_atTop 0
  have hh : ∀ᶠ i in atTop, (d i:ℝ)^2/n i ≤ c^2 := by
    filter_upwards [hs,hp] with i hi hni
    rw [div_le_iff₀ hni]
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hi 2
    rw [mul_pow,Real.sq_sqrt hni.le] at ht
    exact ht
  have h₀ := (Real.tendsto_sqrt_atTop.comp hn').inv_tendsto_atTop.const_mul c
  simp only [Function.comp_def,Pi.inv_apply,mul_zero] at h₀
  have hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
      (.of_forall fun _ => by positivity) ?_
    filter_upwards [hs,hp] with i hi hni
    have hni' := Real.sqrt_pos_of_pos hni
    rw [div_le_iff₀ hni,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ hni']
    simpa only [mul_assoc,←sq,Real.sq_sqrt hni.le] using
      mul_le_mul_of_nonneg_right hi hni'.le
  have h₁ := hx.mul_const (c^2)
  rw [zero_mul] at h₁
  refine ⟨hh,hx,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (.of_forall fun _ => by positivity) ?_⟩
  filter_upwards [hh] with i hi
  rw [show (d i:ℝ)^3/(n i:ℝ)^2 = (d i:ℝ)/n i*((d i:ℝ)^2/n i) by ring]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem actualUpper {n d m : ℕ} {A : ℝ} (hd : 1 ≤ d) (hs : 2*d ≤ n)
    (he : n*d=2*m) (G : Finset (Fin n × Fin n))
    (h : regularCount n d m * finish G G ≤ A) :
    (targets n d).card * finish G G ≤ (targets n d).card / regularCount n d m * A := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (counting_pos hd hs he)]
  linear_combination ((targets n d).card:ℝ) * h

theorem upperRelative {n d m k j : ℕ} {s y b u c : ℝ} (h : pointData n d m k j s y b)
    (hs : (d:ℝ)^2/n ≤ c^2) (hb : c^2 ≤ s)
    (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hx : 2*Real.log c + 102/s ≤ 2*Real.log (multiplier u))
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    (targets n d).card * finish G G ≤
      max 1 ((targets n d).card / regularCount n d m *
        (Real.exp (10*bulkError n d m+10/s) * (1+4/s))) := by
  rcases h.positive.eq_or_lt with rfl|hd
  · exact (matchingUpper h.shape G hG).trans (le_max_left _ _)
  have hi := Real.log_le_log (div_pos (pow_pos h.dpos 2) h.npos) hs
  rw [Real.log_pow,Nat.cast_ofNat] at hi
  exact (actualUpper h.positive h.half h.shape G
    (finiteSubcritical h hd (hs.trans hb) hu hc (by linarith) G hG)).trans (le_max_right _ _)

theorem limitsRelative {s T R E : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (ht : Tendsto T atTop (𝓝 1))
    (hr : Tendsto R atTop (𝓝 1)) (he : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun i => R i * Real.exp (-E i)) atTop (𝓝 1) ∧
    Tendsto (fun i =>
      max 1 (R i*(Real.exp (10*E i+10/s i)*(1+4/s i))) / T i) atTop (𝓝 1) := by
  constructor
  · simpa using hr.mul he.neg.rexp
  have h₁ := (he.const_mul 10).add (hs.inv_tendsto_atTop.const_mul 10)
  have h₂ := (hs.inv_tendsto_atTop.const_mul 4).const_add 1
  have h₀ : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h₃ := h₀.max (hr.mul (h₁.rexp.mul h₂))
  simpa only [Pi.inv_apply,←div_eq_mul_inv,mul_zero,add_zero,Real.exp_zero,
    mul_one,max_self,div_one] using! h₃.div ht one_ne_zero

theorem relative_sandwich {a b w T ε : ℝ} (hp : 0 < T) (hu : T ≤ 1) (hw : 0 ≤ w)
    (ha : 1-ε ≤ a) (hb : b/T ≤ 1+ε) (h₁ : a ≤ w) (h₂ : w ≤ b) :
    |w-1| ≤ ε ∧ |w/T-1| ≤ ε := by
  have h₃ := div_le_div_of_nonneg_right h₂ hp.le
  have h₄ : w ≤ w/T := (le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right hw hu)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Uniform relative convergence for one run and after restarting, below the critical multiplier. -/
theorem relativeUniform (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (u c : ℝ) (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hpos : 0 < c) (hlt : c < multiplier u)
    (hs : ∀ᶠ i in atTop, (d i:ℝ) ≤ c*Real.sqrt (n i))
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      |w-1| ≤ ε ∧ |w/successMass (n i) (d i)-1| ≤ ε := by
  intro ε hε
  obtain ⟨hb,hx,hs'⟩ := rootSmall hn hs
  obtain ⟨hh,hp⟩ := pointScales n d m hn hd hx
  obtain ⟨hr,he⟩ := bulkLimit n d m hn hd hs'
  have ht := (totalVariation n d m hn hd hs' hw).1
  unfold regularEnumeration at hw
  obtain ⟨hl,hu'⟩ := limitsRelative hh ht hw he
  have hc' : 2*Real.log c + 102*(0:ℝ) < 2*Real.log (multiplier u) := by
    linarith [Real.log_lt_log hpos hlt]
  have hgap := ((hh.inv_tendsto_atTop.const_mul 102).const_add
    (2*Real.log c)).eventually_lt_const hc'
  simp only [Pi.inv_apply,←div_eq_mul_inv] at hgap
  filter_upwards [hd,hb,hh.eventually_ge_atTop (c^2),hp,hr,hgap,ht.eventually_const_lt zero_lt_one,
    hl.eventually_const_lt (by linarith : 1-ε < 1),hu'.eventually_lt_const (by linarith : 1 < 1+ε)]
    with i hi hbi hci hpi hri hgi hti hli hui G hG
  have hw' := (finishBounds G G (target_mem.mp hG).1 (Subset.refl _)).1
  exact relative_sandwich hti (success_le _ _) (mul_nonneg (Nat.cast_nonneg _) hw'.le)
    hli.le hui.le (scaledFloor hi.1 hri.1 hi.2 hri.2 G hG)
      (upperRelative hpi hbi hci hu hc hgi.le G hG)

theorem actualLower {n d m : ℕ} {A : ℝ} (hd : 1 ≤ d) (hs : 2*d ≤ n)
    (he : n*d=2*m) (G : Finset (Fin n × Fin n))
    (h : A ≤ regularCount n d m * finish G G) :
    (targets n d).card / regularCount n d m * A ≤ (targets n d).card * finish G G := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (counting_pos hd hs he)]
  linear_combination ((targets n d).card:ℝ) * h

theorem transferUpper {n d m : ℕ} {A B : ℝ} (hd : 1 ≤ d) (hs : 2*d ≤ n)
    (he : n*d=2*m) (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d)
    (hw : (targets n d).card / regularCount n d m ≤ Real.exp 1)
    (hl : ∀ H ∈ targets n d, Real.exp (-A) ≤ regularCount n d m * finish H H)
    (hu : regularCount n d m * finish G G ≤ Real.exp B) :
    let w := (targets n d).card * finish G G
    w ≤ Real.exp (1+B) ∧ w/successMass n d ≤ Real.exp (A+B) := by
  let R := (targets n d).card / regularCount n d m
  have hw' : 0 < R := div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨G,hG⟩))
    (counting_pos hd hs he)
  have ht : R*Real.exp (-A) ≤ successMass n d := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr
      (show (targets n d).Nonempty from ⟨G,hG⟩)))
    have hh := sum_le_sum fun H hH => actualLower hd hs he H (hl H hH)
    rw [sum_const,nsmul_eq_mul,←mul_sum] at hh
    exact hh
  have hp := (mul_pos hw' (Real.exp_pos _)).trans_le ht
  have hh := actualUpper hd hs he G hu
  constructor
  · rw [Real.exp_add]
    exact hh.trans (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [div_le_iff₀ hp]
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le))
  rw [mul_left_comm,←Real.exp_add,show A+B+ -A=B by ring]

theorem uniformEnvelope {n d m k j : ℕ} {s y b T : ℝ} (h : pointData n d m k j s y b)
    (f : ℕ → ℝ) (hT : 0 ≤ T)
    (hf : ∀ q : ℕ, 0 < q →
      q*(Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) (f q)+100/s) ≤ T) :
    envelope n d m k j s f ≤ Real.exp (b+(3*s*k+b^6+T)) := by
  let R := Ioc j (min (4*(2*d*(d+1))) m)
  let U := 3*s*k+b^6+T
  have hu : Real.exp (3*s*k + b^6) ≤ Real.exp U :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right hT)
  have hx (q : ℕ) (hq : q ∈ R) : Real.exp
      (3*s*k+q*(Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) (f q)+100/s)) ≤ Real.exp U := by
    refine Real.exp_le_exp.mpr ?_
    unfold U
    linarith [hf q (Nat.zero_lt_of_lt (mem_Ioc.mp hq).1),show 0 ≤ b^6 by positivity]
  have hh := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hh
  have hv : R.card ≤ m := by unfold R; rw [Nat.card_Ioc]; omega
  refine (add_le_add ((shortScale h).1.trans hu) hh).trans ?_
  rw [←one_add_mul,Real.exp_add b]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hi : (m+1:ℝ) ≤ Real.exp b := (Real.log_le_iff_le_exp (by positivity)).mp
    (by linarith [h.logM])
  linarith [Nat.cast_le (α:=ℝ) |>.mpr hv]

theorem rootFiniteUpper {n d m j : ℕ} {s y b c : ℝ} (h : pointData n d m 0 j s y b)
    (hd : 2 ≤ d) (hc : 0 < c) (hs : (d:ℝ)^2/n ≤ s) (hx : sizeError n d s c ≤ 1)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (10*bulkError n d m+10/s + (b+(b^6+
        d*(extremeRate c + degreeCut c*sizeError n d s c)))) := by
  have hh (q : ℕ) (hq : 0 < q) := rootExponent h.dp hq h.sp hc hx
  let f (q : ℕ) := if hq : 0 < q then (hh q hq).choose else 1
  have hf : admissible d f := by
    intro q hq
    unfold f
    rw [dite_eq_left hq]
    exact ⟨(hh q hq).choose_spec.1,(hh q hq).choose_spec.2.1⟩
  have hT : 0 ≤ (d:ℝ)*(extremeRate c + degreeCut c*sizeError n d s c) := by
    have := h.sp
    have := rate_nonnegative hc
    unfold sizeError degreeCut
    positivity
  have he := uniformEnvelope h f hT (by
    intro q hq
    unfold f
    rw [dite_eq_left hq]
    exact (hh q hq).choose_spec.2.2)
  rw [Nat.cast_zero,mul_zero,zero_add] at he
  rw [Real.exp_add]
  exact (rootUpper h hd hs f hf G hG).trans
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

theorem rootCompare {n d m j : ℕ} {s y b c ε : ℝ} (h : pointData n d m 0 j s y b)
    (hd : 2 ≤ d) (hc : 0 < c) (hs : (d:ℝ)^2/n ≤ s) (hx : sizeError n d s c ≤ 1)
    (hb : b^8 ≤ d) (he : bulkError n d m ≤ 1)
    (hp : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m)
    (hw : (targets n d).card / regularCount n d m ≤ Real.exp 1)
    (hε : degreeCut c*sizeError n d s c + 1/s ≤ ε)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    let w := (targets n d).card * finish G G
    let B := Real.exp ((extremeRate c+ε)*d)
    w ≤ B ∧ w/successMass n d ≤ B := by
  have hu := rootFiniteUpper h hd hc hs hx G hG
  obtain ⟨h₁,h₂⟩ := transferUpper h.positive h.half h.shape G hG hw
    (numericalFloor h.positive h.half h.shape hp) hu
  have ht := h.root_budget hb he
  have hv := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg (α:=ℝ) d)
  exact ⟨h₁.trans (Real.exp_le_exp.mpr (by linarith only [ht,hv])),
    h₂.trans (Real.exp_le_exp.mpr (by linarith only [ht,hv,he]))⟩

/-- Sharp asymptotic upper rate at any positive square-root multiplier. -/
theorem rootExtremeUpper (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let B := Real.exp ((extremeRate c + ε)*d i)
      w ≤ B ∧ w/successMass (n i) (d i) ≤ B := by
  intro ε hε
  unfold regularEnumeration at hw
  have ht := Real.one_lt_exp_iff.mpr (show (0:ℝ)<1 by norm_num)
  filter_upwards [rootApproach n d m hn hd c hc hx ε hε,hw.eventually_lt_const ht]
    with i hi hwi
  obtain ⟨h,hd',hb,hs,hp,he,hx',hε'⟩ := hi
  exact rootCompare h hd' hc hs hx' hb he hp hwi.le hε'

theorem broadFloor {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    Real.exp (-(b^20+y^8*((d:ℝ)^2/n)+4*k)) ≤ regularCount n d m * finish G G := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have hm := target_card h.shape hg hr
  subst m
  obtain ⟨r,E,hx,_⟩ := smoothFar h hd hs
  obtain ⟨ht,hl,_⟩ := graphSmooth hd h.half hg hr hx
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  let _ : Nonempty (Fin G.card ≃ ↥G) := ⟨e⟩
  have hp : 0 < smoothMass G d k := mul_pos
    (gridScale n d G.card h.positive h.half h.shape).1
    (div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  refine le_trans ((Real.le_log_iff_exp_le hp).mp (le_trans ?_ hl)) ht
  have hi := h.far_grid
  have hu := h.width_gain
  have hh : 0 ≤ 36*((d:ℝ)/(n-1:ℝ))*harmonicTail G.card 0 :=
    mul_nonneg (mul_nonneg (by norm_num) h.rho_bound.1) (harmonic_nonneg _ _)
  have hv : (d:ℝ)^2/(12*n) ≤ y^6*((d:ℝ)^2/n) := by
    calc
      _ ≤ (d:ℝ)^2/n := div_le_div_of_nonneg_left (by positivity) h.npos
        (by linarith [h.npos])
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.yo)
  change _ ≤ -(d:ℝ)^2/(12*n)-gridError n d G.card-4*k
  rw [neg_div]
  linarith only [hi,hu,hh,hv,h.rough_short,h.bp,
    Nat.cast_nonneg (α:=ℝ) (max k ⌈b^10⌉₊ - k)]

theorem broadFiniteUpper {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (b^20+y^8*((d:ℝ)^2/n) +
        (b+(3*s*k+b^6+2*Real.exp (100/s)*largeRate n d))) := by
  let f (q : ℕ) := (2*(q:ℝ)/d)^2
  have hf : admissible d f := by
    intro q hq
    have hp : 0 < 2*(q:ℝ)/d := by positivity
    exact ⟨sq_pos_of_pos hp,by unfold f; nlinarith⟩
  have ht : 0 ≤ 2*Real.exp (100/s)*largeRate n d :=
    mul_nonneg (by positivity) h.large_positive.le
  rw [Real.exp_add]
  exact (farUpper h hd hs f hf G hG).trans (mul_le_mul_of_nonneg_left
    (uniformEnvelope h f ht (fun _ hq => growingExponent h.np h.dp hq s))
      (Real.exp_pos _).le)

theorem broadCompare {n d m k j : ℕ} {s y b ε : ℝ} (h : pointData n d m k j s y b)
    (hs : n ≤ d^2) (hw : (targets n d).card / regularCount n d m ≤ Real.exp 1)
    (hε : 2*Real.exp (100/s) + 1/s ≤ 2+ε)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    let w := (targets n d).card * finish G G
    let B := Real.exp ((2+ε)*largeRate n d)
    w ≤ B ∧ w/successMass n d ≤ B := by
  have hd : 2 ≤ d := by
    by_contra! hn
    have hv : d=1 := by have := h.dp; omega
    have hh := h.half
    rw [hv] at hs hh
    norm_num at hs hh
    omega
  obtain ⟨h₁,h₂⟩ := transferUpper h.positive h.half h.shape G hG hw
    (broadFloor h hd hs) (broadFiniteUpper h hd hs G hG)
  have ht := growingErrors h hs
  have hv := mul_le_mul_of_nonneg_right hε h.large_positive.le
  have hp : 0 ≤ b^20+y^8*((d:ℝ)^2/n) := by positivity
  exact ⟨h₁.trans (Real.exp_le_exp.mpr (by linarith only [ht,hv,hp,Nat.cast_nonneg (α:=ℝ) k])),
    h₂.trans (Real.exp_le_exp.mpr (by linarith only [ht,hv]))⟩

/-- Uniform upper rate for sublinear degrees at least the square root of the vertex count. -/
theorem growingExtremeUpper (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, n i ≤ d i ^ 2)
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let B := Real.exp ((2+ε)*largeRate (n i) (d i))
      w ≤ B ∧ w/successMass (n i) (d i) ≤ B := by
  intro ε hε
  obtain ⟨ht,hp⟩ := pointScales n d m hn hd hx
  have hu := ((ht.inv_tendsto_atTop.const_mul 100).rexp.const_mul 2).add
    ht.inv_tendsto_atTop
  simp only [mul_zero,Real.exp_zero,mul_one,add_zero,Pi.inv_apply,←div_eq_mul_inv] at hu
  unfold regularEnumeration at hw
  have hv := Real.one_lt_exp_iff.mpr (show (0:ℝ)<1 by norm_num)
  filter_upwards [hp,hs,hw.eventually_lt_const hv,hu.eventually_lt_const
    (show (2:ℝ)<2+ε by linarith)] with i hi hsi hwi hui
  exact broadCompare hi hsi hwi.le (by simpa only [one_div] using hui.le)

/-- Restarting can only increase the probability of a fixed target. -/
theorem afterRestarts {n d : ℕ} {G : Finset (Fin n × Fin n)} (hG : G ∈ targets n d) :
    let w := ((targets n d).card:ℝ)*finish G G
    w ≤ w/successMass n d := by
  have hp (H) (hH : H ∈ targets n d) : 0 < finish H H := by
    obtain ⟨hg,hr⟩ := target_mem.mp hH
    exact lt_of_lt_of_le (div_pos (by positivity) (pairings_pos _))
      (constantFloor H d hg hr)
  have hs : 0 < successMass n d := sum_pos hp ⟨G,hG⟩
  intro w
  exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (hp G hG).le) (success_le n d))

theorem activityMass {n d m : ℕ} {z b t : ℝ} (hz : 0 < z) (hb : 0 < b)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m)
    (hw : 1/2 ≤ ((targets n d).card:ℝ)/regularCount n d m)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) (D : Finset (Fin n))
    (hc : D.card = d) (hs : cliqueOn G D) (J : Finset (Fin n → ℕ))
    (hj : ∀ j ∈ J, profileOk m D j ∧ t ≤ profileRate n d m j - 2*profileSize j*Real.log z)
    (hm : b*(series 0 z)^d ≤ ∑ j ∈ J, degreeMass z j) :
    Real.exp (t+d*Real.log (series 0 z)+Real.log (b/4)) ≤
      ((targets n d).card:ℝ)*finish G G := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have h1 (j) (h : j ∈ J) : Real.exp t * degreeMass z j ≤
      Real.exp (profileRate n d m j)/degreeWeight j^2 := by
    obtain ⟨ok,hu⟩ := hj j h
    obtain ⟨_,hj',_⟩ := ok
    rw [degreeMass,hj',← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg (degreeWeight j))
    have h2 := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp hu)
    rw [Real.exp_add,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul,Real.exp_natCast_mul,
      Real.exp_log hz] at h2
    exact h2
  have h2 := maximalProfiles G D n d m hg hr hs hc (Fintype.card_fin _)
    (target_card he hg hr) hd hh J (fun j h => (hj j h).1)
  have h3 : Real.exp t * (b * series 0 z^d)/2 ≤ regularCount n d m * finish G G := by
    have h := (mul_le_mul_of_nonneg_left hm (Real.exp_pos t).le)
    rw [mul_sum] at h
    linarith only [h.trans ((sum_le_sum h1).trans h2)]
  have hs' := series_pos 0 hz.le
  refine le_trans ?_ (actualLower (by omega) hh he G h3)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [Real.exp_add,Real.exp_add, Real.exp_log (by positivity),Real.exp_natCast_mul,
    Real.exp_log hs']
  ring

theorem rootData {n d m : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hc : 0 < c) (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) :
    Tendsto (fun i => (d i:ℝ)) atTop atTop ∧
    ∀ᶠ i in atTop, 2 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i ∧
      1/2 ≤ ((targets (n i) (d i)).card:ℝ)/regularCount (n i) (d i) (m i) := by
  have hn' : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hs := Real.tendsto_sqrt_atTop.comp hn'
  have ht : Tendsto (fun i => (d i:ℝ)) atTop atTop := by
    refine (hx.pos_mul_atTop hc hs).congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hsub : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0) := by
    refine (hx.div_atTop hs).congr' ?_
    exact Eventually.of_forall fun i => by
      simp only [Function.comp_def,div_div,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := (pointScales n d m hn hd hsub).2
  unfold regularEnumeration at hw
  refine ⟨ht,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop 2,hw.eventually_const_lt (show (1:ℝ)/2<1 by norm_num)]
    with i hi hi' hwi
  exact ⟨by exact_mod_cast hi',hi.half,hi.shape,hwi.le⟩

theorem activitySlope (c : ℝ) {z : ℝ} (hz : 0 < z) :
    terminalSlope c (degreeMean z) z + Real.log (series 0 z) = objective c (degreeMean z) := by
  have hp := (degreeMeanBounds z hz).1
  rw [objective_stationary c hz,terminalSlope,rate]
  field_simp
  ring

theorem tiltedGraphs (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (z : ℝ) (hz : 0 < z) :
    ∃ B b : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let c' := (d i:ℝ)/Real.sqrt (n i)
      Real.exp (d i*(Real.log (series 0 z) - 3/2*windowMin c' z) -
        z^2/(4*degreeMean z^2)*Real.log (d i) - B) ≤ w ∧
      Real.exp (d i*(objective c (degreeMean z) - ε) + b) ≤ w := by
  have hθ := (degreeMeanBounds z hz).1
  obtain ⟨K,b,hK,hb,hT⟩ := typicalProfiles z hz
  obtain ⟨B,hB⟩ := rootProfiles n d m hn hd c hc hx K (degreeMean z) z hK hθ hz
  refine ⟨B-Real.log (b/4), Real.log (b/4), fun ε hε => ?_⟩
  filter_upwards [(rootData hn hd hc hx hw).2,hB ε hε] with i hi hh
  intro G hG D hc' hs
  obtain ⟨J,hj,hm⟩ := hT (Fin (n i)) D (d i) hc' (by omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  have ha := fun t (h : ∀ j ∈ J, profileOk (m i) D j ∧
      t ≤ profileRate (n i) (d i) (m i) j - 2*profileSize j*Real.log z) =>
    activityMass hz hb h₁ h₂ h₃ h₄ G hG D hc' hs J h hm
  dsimp only
  constructor
  · refine le_trans (le_of_eq ?_) (ha
      (-3*(d i:ℝ)/2 * windowMin (d i/Real.sqrt (n i)) z -
        z^2/(4*degreeMean z^2)*Real.log (d i) - B) ?_)
    · congr 1
      ring
    intro j h
    obtain ⟨hl,he,hu⟩ := hj j h
    have ht := hh j he hu
    exact ⟨ht.1 D hl,ht.2.1⟩
  refine le_trans (le_of_eq ?_) (ha (d i*(terminalSlope c (degreeMean z) z - ε)) ?_)
  · rw [← activitySlope c hz]
    congr 1
    ring
  intro j h
  obtain ⟨hl,he,hu⟩ := hj j h
  have ht := hh j he hu
  exact ⟨ht.1 D hl,ht.2.2⟩

/-- Lower envelope for clique-containing targets at every positive activity. -/
theorem windowLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (z : ℝ) (hz : 0 < z) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let c' := (d i:ℝ)/Real.sqrt (n i)
      Real.exp (d i*(Real.log (series 0 z) - 3/2*windowMin c' z) -
        z^2/(4*degreeMean z^2)*Real.log (d i) - B) ≤ w ∧
      w ≤ w/successMass (n i) (d i) := by
  obtain ⟨B,_,h⟩ := tiltedGraphs n d m hn hd c hc hx hw z hz
  refine ⟨B,?_⟩
  filter_upwards [h 1 one_pos] with i hi
  exact fun G hG D hc' hs => ⟨(hi G hG D hc' hs).1,afterRestarts hG⟩

theorem window_tangent {u C : ℝ} (hu : 0 < u) (hC : 0 < C)
    (hcrit : 3*degreeMean u = 2*Real.log (series 0 u)) :
    degreeMean u * (1 - multiplier u/C) ≤
      Real.log (series 0 u) - 3/2 * windowMin C u := by
  let θ := degreeMean u
  let w := windowMin C u
  have hw : 0 < w := Real.exp_pos _
  have hθ : 0 < θ := (degreeMeanBounds u hu).1
  have hw' : w*Real.sqrt w = u/(2*C) := by
    apply Real.log_injOn_pos (by exact mul_pos hw (Real.sqrt_pos.mpr hw))
      (by exact div_pos hu (mul_pos (show (0:ℝ)<2 by norm_num) hC))
    rw [Real.log_mul hw.ne' (by positivity),Real.log_sqrt hw.le]
    unfold w windowMin
    rw [Real.log_exp]
    ring
  have ha : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have h1 : 3*w/2 ≤ θ/2 + w*Real.sqrt w/Real.sqrt θ := by
    apply le_of_mul_le_mul_left _ ha
    have hh := mul_nonneg (sq_nonneg (Real.sqrt w - Real.sqrt θ))
      (show 0 ≤ 2*Real.sqrt w + Real.sqrt θ by positivity)
    rw [mul_add,mul_div_cancel₀ _ ha.ne']
    have h₂ := Real.sq_sqrt hw.le
    have h₃ := Real.sq_sqrt hθ.le
    linear_combination hh/2 + (Real.sqrt w - 3*Real.sqrt θ/2)*h₂ + (Real.sqrt θ/2)*h₃
  have h2 : w*Real.sqrt w/Real.sqrt θ = θ*(multiplier u/C) := by
    rw [hw',multiplier]
    change _ = θ*(u/(2*θ*Real.sqrt θ)/C)
    field_simp
  rw [h2] at h1
  unfold θ w at *
  linarith

theorem criticalCost {u : ℝ} (hu : 0 < u) :
    u^2/(4*degreeMean u^2) = degreeMean u * multiplier u^2 := by
  have hp := (degreeMeanBounds u hu).1
  rw [multiplier,div_pow,mul_pow,Real.sq_sqrt hp.le]
  field_simp
  ring

/-- Critical tangent with an explicit coefficient for the logarithmic correction. -/
theorem criticalLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (u : ℝ) (hu : 0 < u)
    (hcrit : 3*degreeMean u = 2*Real.log (series 0 u)) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (degreeMean u *
        (d i - multiplier u*Real.sqrt (n i) - multiplier u^2*Real.log (d i)) - B) ≤ w ∧
      w ≤ w/successMass (n i) (d i) := by
  obtain ⟨B,h⟩ := windowLower n d m hn hd c hc hx hw u hu
  refine ⟨B,?_⟩
  filter_upwards [h,hd,hn.eventually (eventually_gt_atTop 0)] with i hi hd' hn'
  intro G hG D hc' hs
  obtain ⟨ht,hr⟩ := hi G hG D hc' hs
  have hd₀ : 0 < (d i:ℝ) := Nat.cast_pos.mpr hd'.1
  have hC : 0 < (d i:ℝ)/Real.sqrt (n i) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (window_tangent hu hC hcrit) hd₀.le
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) ht,hr⟩
  rw [criticalCost hu]
  have h₂ : d i*(degreeMean u*(1-multiplier u/(d i/Real.sqrt (n i)))) =
      degreeMean u*(d i - multiplier u*Real.sqrt (n i)) := by
    rw [div_div_eq_mul_div]
    field_simp
  rw [h₂] at h₁
  linarith only [h₁]

/-- All targets with a clique of the prescribed size attain the optimized exponent. -/
theorem rootExtremeLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp ((extremeRate c - ε)*d i) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by
  intro ε hε
  obtain ⟨θ,hθ,hθ'⟩ : ∃ θ > 0, extremeRate c - ε/4 < objective c θ := by
    by_contra! he
    linarith [rate_sup_le he]
  obtain ⟨z,hz,rfl⟩ := meanSurjective hθ
  obtain ⟨_,b,h⟩ := tiltedGraphs n d m hn hd c hc hx hw z hz
  have ht := (rootData hn hd hc hx hw).1
  filter_upwards [h (ε/4) (by positivity),ht.eventually_ge_atTop (-2*b/ε)] with i hi hi'
  intro G hG D hc' hs
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) (hi G hG D hc' hs).2,afterRestarts hG⟩
  rw [div_le_iff₀ hε] at hi'
  linarith only [hi',mul_le_mul_of_nonneg_left hθ'.le (Nat.cast_nonneg (α:=ℝ) (d i))]

theorem constantGraphs {n d m q k : ℕ} {T : ℝ}
    (hd : 1 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m)
    (hw : Real.exp (-1) ≤ ((targets n d).card:ℝ)/regularCount n d m)
    (hk : 1 ≤ k) (hk' : 8*k ≤ d) (hq : d*k = 2*q) (ht : T ≤ constantRate n d m q k)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) (D : Finset (Fin n))
    (hc : D.card = d) (hs : cliqueOn G D) :
    let w := ((targets n d).card:ℝ)*finish G G
    Real.exp (T-1) ≤ w ∧ w ≤ w/successMass n d := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have h := constantProfile G D n d m q k hg hr hs hc (Fintype.card_fin _)
    (target_card he hg hr) (by omega) hh hk hk' hq
  refine ⟨le_trans ?_ (actualLower hd hh he G h),afterRestarts hG⟩
  rw [sub_eq_neg_add,Real.exp_add]
  exact mul_le_mul hw (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans hw)

theorem largeScale_top {n d : ℕ → ℕ}
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop) :
    Tendsto (fun i => largeRate (n i) (d i)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hp
  filter_upwards with i
  unfold largeRate
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show d i^2 ≤ d i^3 from
    by nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) (d i)])) (by positivity)

/-- Sharp lower exponent along growing sublinear degree sequences. -/
theorem growingExtremeLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp ((2-ε)*largeRate (n i) (d i)) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by
  intro ε hε
  have hs := (pointScales n d m hn hd hx).2
  have hd' := hs.mono fun i h => And.intro h.positive (And.intro h.half h.shape)
  have hl := growingProfiles n d m hn hd' hp hx (ε/2) (by positivity)
  unfold regularEnumeration at hw
  have h₀ := Real.exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num)
  filter_upwards [hl,hd',hw.eventually_const_lt h₀,
    (largeScale_top hp).eventually_ge_atTop (2/ε)] with i hi hh hw' ht
  obtain ⟨q,k,hk,hk',hq,h⟩ := hi
  obtain ⟨hd₁,hh',he⟩ := hh
  intro G hG D hc hs'
  have hu := constantGraphs hd₁ hh' he hw'.le hk hk' hq h G hG D hc hs'
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) hu.1,hu.2⟩
  rw [div_le_iff₀ hε] at ht
  unfold largeRate at *
  linarith only [ht]

/-- Exponential obstruction throughout the range above the square-root scale up to half the order. -/
theorem denseExtremeLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) :
    ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (Real.exp (-64)*largeRate (n i) (d i) - 1) ≤ w ∧
      w ≤ w/successMass (n i) (d i) := by
  have hl := denseProfiles n d m hn hd hp
  unfold regularEnumeration at hw
  have h₀ := Real.exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num)
  filter_upwards [hl,hd,hw.eventually_const_lt h₀] with i hi hh hw'
  obtain ⟨q,k,hk,hk',hq,h⟩ := hi
  obtain ⟨hd₁,hh',he⟩ := hh
  exact fun G hG D hc hs' => constantGraphs hd₁ hh' he hw'.le hk hk' hq h G hG D hc hs'

/-- Probability of a target divided by its uniform probability. The flag
selects independent restarts, or the mass in a single run. -/
def likelihood (n d : ℕ) (retry : Bool) (G : Finset (Fin n × Fin n)) : ℝ :=
  let w := ((targets n d).card:ℝ)*finish G G
  if retry then w/successMass n d else w

/-- Largest likelihood over the family of regular graphs. -/
def maximumLikelihood (n d : ℕ) (retry : Bool) : ℝ :=
  sSup (likelihood n d retry '' (targets n d : Set (Finset (Fin n × Fin n))))

/-- Bounds at a fixed scale. Every target with the clique attains the lower bound. -/
def controls (n d : ℕ) (retry : Bool) (a b : ℝ) : Prop :=
  ∀ G ∈ targets n d, likelihood n d retry G ≤ b ∧
    ∀ D : Finset (Fin n), D.card = d → cliqueOn G D → a ≤ likelihood n d retry G

theorem controls_of_bounds {n d : ℕ} {a b : ℝ} (retry : Bool)
    (h₁ : ∀ G ∈ targets n d, ∀ D : Finset (Fin n), D.card = d → cliqueOn G D →
      let w := ((targets n d).card:ℝ)*finish G G
      a ≤ w ∧ w ≤ w/successMass n d)
    (h₂ : ∀ G ∈ targets n d,
      let w := ((targets n d).card:ℝ)*finish G G
      w ≤ b ∧ w/successMass n d ≤ b) : controls n d retry a b := by
  intro G hG
  cases retry
  · exact ⟨(h₂ G hG).1,fun D hc hs => (h₁ G hG D hc hs).1⟩
  exact ⟨(h₂ G hG).2,fun D hc hs => (h₁ G hG D hc hs).1.trans (h₁ G hG D hc hs).2⟩

theorem witness {n d m : ℕ} (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    ∃ G ∈ targets n d, robust G d ∧ ∃ D : Finset (Fin n), D.card = d ∧ cliqueOn G D := by
  obtain ⟨G,hg,hr,hc,D,hD,ho⟩ := connectedClique n d hd hs ⟨m,by omega⟩
  exact ⟨G,target_mem.mpr ⟨hg,hr⟩,hc,D,hD,ho⟩

theorem controls_max {n d m : ℕ} {retry : Bool} {a b : ℝ}
    (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) (h : controls n d retry a b) :
    a ≤ maximumLikelihood n d retry ∧ maximumLikelihood n d retry ≤ b := by
  obtain ⟨G,hG,_,D,hD,ho⟩ := witness hd hs he
  have hu : ∀ w ∈ likelihood n d retry '' (targets n d : Set (Finset (Fin n × Fin n))),
      w ≤ b := by
    rintro _ ⟨H,hH,rfl⟩
    exact (h H hH).1
  have hw : likelihood n d retry G ∈
      likelihood n d retry '' (targets n d : Set (Finset (Fin n × Fin n))) :=
    ⟨G,hG,rfl⟩
  exact ⟨((h G hG).2 D hD ho).trans (le_csSup ⟨b,hu⟩ hw),csSup_le ⟨_,hw⟩ hu⟩

theorem rate_of_controls {a Z : ℕ → ℝ} {c : ℝ} (ha : ∀ᶠ i in atTop, 0 < a i)
    (hz : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, Real.exp ((c-ε)*a i) ≤ Z i ∧
      Z i ≤ Real.exp ((c+ε)*a i)) :
    Tendsto (fun i => Real.log (Z i)/a i) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [ha,hz (ε/2) (by positivity)] with i hi h
  have hp := (Real.exp_pos _).trans_le h.1
  have h₁ := Real.log_le_log (Real.exp_pos _) h.1
  have h₂ := Real.log_le_log hp h.2
  rw [Real.log_exp] at h₁ h₂
  have h₁' := (le_div_iff₀ hi).mpr h₁
  have h₂' := (div_le_iff₀ hi).mpr h₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁',h₂',hε]

theorem root_controls {n d m : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hc : 0 < c) (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (retry : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, controls (n i) (d i) retry (Real.exp ((extremeRate c-ε)*d i))
      (Real.exp ((extremeRate c+ε)*d i)) := by
  filter_upwards [rootExtremeLower n d m hn hd c hc hx hw ε hε,
    rootExtremeUpper n d m hn hd c hc hx hw ε hε] with i h₁ h₂
  exact controls_of_bounds retry h₁ h₂

theorem beyondRoot {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop) :
    ∀ᶠ i in atTop, 2 ≤ d i ∧ n i ≤ d i^2 := by
  filter_upwards [hn.eventually_ge_atTop 2,hp.eventually_ge_atTop 1] with i hn' hp'
  have hn₁ : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
  rw [le_div_iff₀ hn₁,one_mul] at hp'
  have h : n i ≤ d i ^ 2 := by exact_mod_cast hp'
  exact ⟨by nlinarith,h⟩

theorem growing_controls {n d m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) (retry : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, controls (n i) (d i) retry (Real.exp ((2-ε)*largeRate (n i) (d i)))
      (Real.exp ((2+ε)*largeRate (n i) (d i))) := by
  have hs := (beyondRoot hn hp).mono fun i h => h.2
  filter_upwards [growingExtremeLower n d m hn hd hx hp hw ε hε,
    growingExtremeUpper n d m hn hd hx hs hw ε hε] with i h₁ h₂
  exact controls_of_bounds retry h₁ h₂

/-- At the square-root scale the logarithm of the largest likelihood per vertex of the clique has limit J(c). -/
theorem rootMaximum (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (retry : Bool) :
    Tendsto (fun i => Real.log (maximumLikelihood (n i) (d i) retry)/d i)
      atTop (𝓝 (extremeRate c)) := by
  obtain ⟨ht,hs⟩ := rootData hn hd hc hx hw
  apply rate_of_controls (ht.eventually_gt_atTop 0)
  intro ε hε
  filter_upwards [hs,root_controls hn hd hc hx hw retry hε] with i hi h
  exact controls_max hi.1 hi.2.1 hi.2.2.1 h

/-- Above the square-root scale and for sublinear degree, the maximal log likelihood is asymptotic to 2d³/n. -/
theorem growingMaximum (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) (retry : Bool) :
    Tendsto (fun i => Real.log (maximumLikelihood (n i) (d i) retry)/largeRate (n i) (d i))
      atTop (𝓝 2) := by
  apply rate_of_controls ((largeScale_top hp).eventually_gt_atTop 0)
  intro ε hε
  filter_upwards [beyondRoot hn hp,(pointScales n d m hn hd hx).2,
    growing_controls hn hd hx hp hw retry hε] with i hi hh h
  exact controls_max hi.1 hh.half hh.shape h

/-- Every target containing a d-clique attains the root-scale rate. -/
theorem rootClique (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (retry : Bool)
    (G : ∀ i, Finset (Fin (n i) × Fin (n i)))
    (hG : ∀ᶠ i in atTop, G i ∈ targets (n i) (d i) ∧
      ∃ D : Finset (Fin (n i)), D.card = d i ∧ cliqueOn (G i) D) :
    Tendsto (fun i => Real.log (likelihood (n i) (d i) retry (G i))/d i)
      atTop (𝓝 (extremeRate c)) := by
  apply rate_of_controls ((rootData hn hd hc hx hw).1.eventually_gt_atTop 0)
  intro ε hε
  filter_upwards [hG,root_controls hn hd hc hx hw retry hε] with i hi h
  obtain ⟨hg,D,hD,ho⟩ := hi
  exact ⟨(h (G i) hg).2 D hD ho,(h (G i) hg).1⟩

/-- Every target containing a d-clique attains the large-degree rate. -/
theorem growingClique (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) (retry : Bool)
    (G : ∀ i, Finset (Fin (n i) × Fin (n i)))
    (hG : ∀ᶠ i in atTop, G i ∈ targets (n i) (d i) ∧
      ∃ D : Finset (Fin (n i)), D.card = d i ∧ cliqueOn (G i) D) :
    Tendsto (fun i => Real.log (likelihood (n i) (d i) retry (G i))/largeRate (n i) (d i))
      atTop (𝓝 2) := by
  apply rate_of_controls ((largeScale_top hp).eventually_gt_atTop 0)
  intro ε hε
  filter_upwards [hG,growing_controls hn hd hx hp hw retry hε] with i hi h
  obtain ⟨hg,D,hD,ho⟩ := hi
  exact ⟨(h (G i) hg).2 D hD ho,(h (G i) hg).1⟩

theorem multiplier_positive {u : ℝ} (hu : 0 < u) : 0 < multiplier u := by
  have h := degreeMean_pos hu
  unfold multiplier
  positivity

/-- The window lower bound gives divergent ratios on maximally connected targets. -/
theorem criticalTargets (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (u : ℝ) (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 (multiplier u)))
    (hs : Tendsto (fun i => (d i:ℝ) - multiplier u * Real.sqrt (n i) -
      multiplier u^2*Real.log (d i)) atTop atTop)
    (hw : regularEnumeration n d m) :
    ∀ B : ℝ, ∀ᶠ i in atTop, ∃ G ∈ targets (n i) (d i), robust G (d i) ∧
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      B ≤ w ∧ w ≤ w/successMass (n i) (d i) := by
  have hpos := multiplier_positive hu
  obtain ⟨C,hh⟩ := criticalLower n d m hn hd _ hpos hx hw _ hu hc
  have hd' := (rootData hn hd hpos hx hw).2
  have ht := hs.const_mul_atTop (degreeMean_pos hu)
  have h₁ : Tendsto (fun i => degreeMean u *
      (d i - multiplier u * Real.sqrt (n i) - multiplier u^2*Real.log (d i)) - C)
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [ht.eventually_ge_atTop (b+C)] with i hi
    exact le_sub_iff_add_le.mpr hi
  intro B
  filter_upwards [hh,hd',(Real.tendsto_exp_atTop.comp h₁).eventually_ge_atTop B]
    with i hi hd₁ hb
  obtain ⟨G,hG,hg,D,hD,ho⟩ := witness hd₁.1 hd₁.2.1 hd₁.2.2.1
  have hw' := hi G hG D hD ho
  exact ⟨G,hG,hg,hb.trans hw'.1,hw'.2⟩

/-- To prove a positive uniform rate on a half-line of scales, it suffices
to handle positive finite limits and divergence along arbitrary subsequences. -/
theorem half_line {x : ℕ → ℝ} {c : ℝ} (hx : ∀ᶠ i in atTop, c ≤ x i)
    (P : ℕ → ℝ → Prop)
    (hfin : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ C : ℝ, c ≤ C →
      Tendsto (x ∘ φ) atTop (𝓝 C) → ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) →
      ∀ᶠ i in atTop, P (φ i) (r i))
    (hinf : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Tendsto (x ∘ φ) atTop atTop → ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) →
      ∀ᶠ i in atTop, P (φ i) (r i)) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, P i δ := by
  by_contra h
  let r (i : ℕ) := (1:ℝ)/(i+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbad (i : ℕ) : ∃ j, i ≤ j ∧ ¬P j (r i) := by
    by_contra h'
    push Not at h'
    exact h ⟨r i,by unfold r; positivity,eventually_atTop.mpr ⟨i,h'⟩⟩
  choose φ hφ hp using hbad
  have htop : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  by_cases h₁ : Tendsto (x ∘ φ) atTop atTop
  · obtain ⟨i,hi⟩ := (hinf φ htop h₁ r hr).exists
    exact hp i hi
  rw [tendsto_atTop] at h₁
  obtain ⟨B,hB⟩ := not_forall.mp h₁
  have hb : ∃ᶠ i in atTop, (x ∘ φ) i ∈ Set.Icc c B := by
    apply ((not_eventually.mp hB).and_eventually (htop.eventually hx)).mono
    exact fun i hi => ⟨hi.2,le_of_not_ge hi.1⟩
  obtain ⟨C,hC,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq' hb
  have hs := hψ.tendsto_atTop
  obtain ⟨i,hi⟩ := (hfin (φ ∘ ψ) (htop.comp hs) C hC.1 ht _ (hr.comp hs)).exists
  exact hp (ψ i) hi

theorem finite_obstruction {n d m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hw : regularEnumeration n d m)
    {c : ℝ} (hc : 0 < c) (hpos : 0 < extremeRate c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ G ∈ targets (n i) (d i), robust G (d i) ∧
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (r i*d i) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by
  have hd' := hd.mono fun i hi => And.intro hi.1 hi.2.2
  have hh := rootExtremeLower n d m hn hd' c hc hx hw (extremeRate c/2) (by positivity)
  filter_upwards [hh,(rootData hn hd' hc hx hw).2,
    hr.eventually_le_const (show 0 < extremeRate c - extremeRate c/2 by linarith)]
    with i hi hd₁ hb
  obtain ⟨G,hG,hg,D,hD,ho⟩ := witness hd₁.1 hd₁.2.1 hd₁.2.2.1
  have hw' := hi G hG D hD ho
  exact ⟨G,hG,hg,(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg _))).trans hw'.1,hw'.2⟩

theorem unbounded_obstruction {n d m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hw : regularEnumeration n d m)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop atTop)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ G ∈ targets (n i) (d i), robust G (d i) ∧
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (r i*d i) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by
  have hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop := by
    simpa only [← sq,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using hx.atTop_mul_atTop₀ hx
  have ht := hp.const_mul_atTop (Real.exp_pos (-64))
  filter_upwards [denseExtremeLower n d m hn hd hp hw,hd,beyondRoot hn hp,
    hr.eventually_le_const zero_lt_one,ht.eventually_ge_atTop 2] with i hi hd₁ he hr' ht'
  obtain ⟨G,hG,hg,D,hD,ho⟩ := witness he.1 hd₁.2.1 hd₁.2.2
  have hw' := hi G hG D hD ho
  refine ⟨G,hG,hg,(Real.exp_le_exp.mpr ?_).trans hw'.1,hw'.2⟩
  have hd₂ : (1:ℝ) ≤ d i := by exact_mod_cast hd₁.1
  have hl := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) (d i))
  have hb := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α:=ℝ) (d i))
  unfold largeRate
  rw [show (d i:ℝ)^3/n i = ((d i:ℝ)^2/n i)*d i by ring]
  linarith only [hl,hb,hd₂]

/-- Failure of pointwise uniformity has exponential size for every degree sequence above the threshold by a fixed factor, up to degree n/2. -/
theorem supercriticalTargets (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (u c : ℝ) (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hlt : multiplier u < c)
    (hs : ∀ᶠ i in atTop, c*Real.sqrt (n i) ≤ (d i:ℝ))
    (hw : regularEnumeration n d m) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∃ G ∈ targets (n i) (d i), robust G (d i) ∧
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (δ*d i) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by
  have hh : ∀ᶠ i in atTop, c ≤ (d i:ℝ)/Real.sqrt (n i) := by
    filter_upwards [hs,hn.eventually_gt_atTop 0] with i hi hn'
    exact (le_div_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn'))).mpr hi
  unfold regularEnumeration at hw
  apply half_line hh
  · intro φ hφ C hC ht r hr
    have hu' := (multiplier_positive hu).trans (hlt.trans_le hC)
    have hj := (extremeSign u C hu hu' hc).2.2.2.mpr (hlt.trans_le hC)
    exact finite_obstruction (n:=n ∘ φ) (d:=d ∘ φ) (m:=m ∘ φ)
      (hn.comp hφ) (hφ.eventually hd) (hw.comp hφ) hu' hj ht hr
  intro φ hφ ht r hr
  exact unbounded_obstruction (n:=n ∘ φ) (d:=d ∘ φ) (m:=m ∘ φ)
    (hn.comp hφ) (hφ.eventually hd) (hw.comp hφ) ht hr

/-- Threshold for the likelihood of an individual graph after restarting. -/
def tolerance (n d : ℕ) : ℝ := Real.sqrt (variation n d) + 1/((n:ℝ)+1)

/-- The graphs whose relative error exceeds the tolerance. -/
def exceptional (n d : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (targets n d).filter (fun G => tolerance n d < |likelihood n d true G - 1|)

/-- Uniform legal point choices give the one-run mass. Summing over the first successful run gives the output law. -/
theorem samplerProbability (n d : ℕ) (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    let a := draw G (n*d/2) ∅ (fun _ => (univ : Finset (Fin d)))
    let s := successMass n d
    a = finish G G ∧ 0 < s ∧ s ≤ 1 ∧ HasSum (fun k : ℕ => (1-s)^k * a) (finish G G / s) := by
  intro a s
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have he : a = finish G G := by simpa [a] using oneRun G d hg hr
  have hs : 0 < s :=
    sum_pos (fun H hH => (finishBounds H H (target_mem.mp hH).1 (Subset.refl _)).1) ⟨G,hG⟩
  rw [he]
  exact ⟨rfl,hs,success_le _ _,retryLaw _ _ hs (success_le _ _)⟩

/-- Finite comparison for the regular sampler from the incident-pair tilt. -/
theorem finitePairFloor (n d : ℕ) (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d)
    (hd : 2 ≤ d) (hn : 0 < n)
    (hs : 200*((d:ℝ)-1)^2 * harmonicTail G.card 0 ≤ G.card) :
    pairFloor G.card d n ≤ finish G G := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have he := handshaking hg hr
  rw [Fintype.card_fin] at he
  have hm : 0 < G.card := by
    have h : n*d = 2*G.card := by exact_mod_cast he
    exact Nat.pos_of_mul_pos_left (h ▸ Nat.mul_pos hn (by omega))
  obtain ⟨ha,hb⟩ := regime _ _ hm hd hs
  simpa using individualFloor G d hg hr ha hb

open Pairing in
private theorem matching_full (n m : ℕ) :
    full (fun _ : Fin n => 1) m = univ := by
  apply filter_true_of_mem
  intro π _
  have hinj : Function.Injective (label π) := by
    intro x y he
    exact π.injective (Sigma.ext he (heq_of_eq (Subsingleton.elim _ _)))
  have hnil : univ.filter (bad π) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases (mem_filter.mp hx).2 with h|⟨y,hy,h⟩
    · exact mate_ne x (hinj h).symm
    exact hy (hinj (congrArg Prod.fst h))
  have h := bad_count π
  rw [hnil,card_empty,defect] at h
  have := support_le π
  omega

open Pairing in
theorem matching_count (n m : ℕ) (he : n = 2*m) :
    pairings m ≤ ((targets n 1).card:ℝ) := by
  let j := fun _ : Fin n => 1
  have hj : ∑ v, j v = 2*m := by simp [j,he]
  have ht : realizations j = targets n 1 := by
    ext G
    rw [target_mem]
    simp only [realizations,mem_filter,mem_univ,true_and,regular,j,funext_iff]
  have hw : degreeWeight j = 1 := by simp [degreeWeight,j]
  have h := layouts_le hj (fun _ => (1:ℝ)) (fun _ => zero_le_one)
  rw [matching_full,ht,hw,mul_one,sum_const,card_univ,card_layout hj,
    sum_const,nsmul_eq_mul,mul_one,nsmul_eq_mul,mul_one] at h
  have heq := (div_eq_iff (show (2:ℝ)^m ≠ 0 by positivity)).mp (pairing_factorial m)
  rw [heq] at h
  exact le_of_mul_le_mul_left (by simpa [mul_assoc,mul_comm,mul_left_comm] using h)
    (show 0 < (m.factorial:ℝ)*2^m by positivity)

/-- Every assignment of the points realizes a matching at degree one. -/
theorem exactMatching (n m : ℕ) (he : n = 2*m) :
    successMass n 1 = 1 ∧ ∀ G ∈ targets n 1, ((targets n 1).card:ℝ)*finish G G = 1 := by
  have hm := matching_count n m he
  have h₁ : successMass n 1 = (targets n 1).card / pairings m := by
    unfold successMass
    rw [sum_congr rfl (fun G hG => matchingProbability (by omega : n*1 = 2*m) G hG),
      sum_const,nsmul_eq_mul,mul_one_div]
  have hs : successMass n 1 = 1 := le_antisymm (success_le _ _)
    (h₁.symm ▸ (one_le_div (pairings_pos m)).mpr hm)
  refine ⟨hs,fun G hG => ?_⟩
  rw [matchingProbability (by omega : n*1 = 2*m) G hG,mul_one_div,←h₁,hs]

theorem signedEvents {n d : ℕ} (ht : (targets n d).Nonempty)
    (B : Finset (Finset (Fin n × Fin n))) :
    (∑ G ∈ B, (likelihood n d true G - 1)) =
      (targets n d).card * ((∑ G ∈ B, finish G G) / successMass n d -
         B.card / ((targets n d).card:ℝ)) := by
  have hn : 0 < ((targets n d).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
  simp only [likelihood,ite_true,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    div_eq_mul_inv,←sum_mul,←mul_sum]
  field_simp

/-- An upper bound on the relative error of every target is equivalent to the same bound for all nonempty events. -/
theorem relativeEvents (n d : ℕ) (ε : ℝ) :
    (∀ G ∈ targets n d, |likelihood n d true G - 1| ≤ ε) ↔
    ∀ B ⊆ targets n d, B.Nonempty →
      |(∑ G ∈ B, finish G G) / successMass n d /
        (B.card / ((targets n d).card:ℝ)) - 1| ≤ ε := by
  constructor
  · intro h B hb hB
    have ht := hB.mono hb
    have hn : 0 < ((targets n d).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
    have hc : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
    have hh := (abs_sum_le_sum_abs (fun G => likelihood n d true G - 1) B).trans
      (sum_le_sum (fun G hG => h G (hb hG)))
    rw [signedEvents ht B,sum_const,nsmul_eq_mul] at hh
    have he : (∑ G ∈ B, finish G G) / successMass n d /
        (B.card / ((targets n d).card:ℝ)) - 1 =
        (targets n d).card * ((∑ G ∈ B, finish G G) / successMass n d -
         B.card / ((targets n d).card:ℝ)) / B.card := by
      field_simp
    rw [he,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm ε]
    exact hh
  intro h G hG
  have hh := h {G} (singleton_subset_iff.mpr hG) (singleton_nonempty _)
  simp only [sum_singleton,card_singleton,Nat.cast_one] at hh
  simpa [likelihood,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh

theorem event_le_variation {n d : ℕ} {B : Finset (Finset (Fin n × Fin n))}
    (hb : B ⊆ targets n d) :
    |(∑ G ∈ B, finish G G) / successMass n d -
      B.card / ((targets n d).card:ℝ)| ≤ variation n d :=
  le_sup' (fun C => |(∑ G ∈ C, finish G G) / successMass n d -
    C.card / ((targets n d).card:ℝ)|) (mem_powerset.mpr hb)

theorem variation_sum {n d : ℕ} (ht : (targets n d).Nonempty)
    {B : Finset (Finset (Fin n × Fin n))} (hb : B ⊆ targets n d) :
    (∑ G ∈ B, |likelihood n d true G - 1|) ≤
      2 * (targets n d).card * variation n d := by
  let F (G : Finset (Fin n × Fin n)) := likelihood n d true G - 1
  have h (C : Finset (Finset (Fin n × Fin n))) (hc : C ⊆ B) :
      |∑ G ∈ C, F G| ≤ (targets n d).card * variation n d := by
    unfold F
    rw [signedEvents ht C,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (event_le_variation (hc.trans hb)) (by positivity)
  let A := B.filter (fun G => 0 ≤ F G)
  let D := B.filter (fun G => ¬ 0 ≤ F G)
  have ha := (abs_le.mp (h A (filter_subset _ _))).2
  have hd := (abs_le.mp (h D (filter_subset _ _))).1
  have he : ∑ G ∈ B, |F G| = ∑ G ∈ A, F G - ∑ G ∈ D, F G := by
    rw [←sum_filter_add_sum_filter_not B (fun G => 0 ≤ F G),sub_eq_add_neg,←sum_neg_distrib]
    exact congrArg₂ (· + ·)
      (sum_congr rfl (fun G hG => abs_of_nonneg (mem_filter.mp hG).2))
      (sum_congr rfl (fun G hG => abs_of_neg (lt_of_not_ge (mem_filter.mp hG).2)))
  change ∑ G ∈ B, |F G| ≤ _
  rw [he]
  linarith only [ha,hd]

/-- The tolerance controls both the uniform measure and the output measure of the exceptional set. -/
theorem exceptionalBound (n d : ℕ) (ht : (targets n d).Nonempty) :
    let N := ((targets n d).card:ℝ)
    let B := exceptional n d
    let h := tolerance n d
    (B.card:ℝ)/N ≤ 2*h ∧
      (∑ G ∈ B, finish G G)/successMass n d ≤ 2*h+variation n d ∧
      ∀ G ∈ targets n d, G ∉ B → |likelihood n d true G - 1| ≤ h := by
  intro N B h
  have hb : B ⊆ targets n d := filter_subset _ _
  have hn : 0 < N := Nat.cast_pos.mpr (card_pos.mpr ht)
  have hh : 0 < h := by unfold h tolerance; positivity
  have hs : variation n d ≤ h^2 := by
    have hv := variation_nonnegative n d
    simpa [Real.sq_sqrt hv] using pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show Real.sqrt (variation n d) ≤ h from le_add_of_nonneg_right (by positivity)) 2
  have hw : (B.card:ℝ)/N ≤ 2*h := by
    have hc : (B.card:ℝ)*h ≤ ∑ G ∈ B, |likelihood n d true G - 1| := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun G hG => le_of_lt (mem_filter.mp hG).2
    have hv := (hc.trans (variation_sum ht hb)).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [div_le_iff₀ hn]
    apply le_of_mul_le_mul_right _ hh
    exact hv.trans_eq (by unfold N; ring)
  refine ⟨hw,?_,?_⟩
  · have hv := (abs_le.mp (event_le_variation hb)).2
    unfold N at hw
    linarith only [hv,hw]
  intro G hG hg
  exact le_of_not_gt (fun he => hg (mem_filter.mpr ⟨hG,he⟩))

/-- Individual likelihoods converge uniformly outside a set of vanishing measure under both laws. -/
theorem typicalRatios (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hs : Tendsto (fun i => (d i:ℝ)^3/(n i:ℝ)^2) atTop (𝓝 0))
    (hw : regularEnumeration n d m) :
    Tendsto (fun i => tolerance (n i) (d i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ((exceptional (n i) (d i)).card:ℝ) /
      ((targets (n i) (d i)).card:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => (∑ G ∈ exceptional (n i) (d i), finish G G) /
      successMass (n i) (d i)) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := totalVariation n d m hn hd hs hw
  have ht : Tendsto (fun i => tolerance (n i) (d i)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero,Function.comp_def,tolerance] using h₂.sqrt.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
  have ht₂ := ht.const_mul 2
  rw [mul_zero] at ht₂
  unfold regularEnumeration at hw
  have he := (hw.eventually_const_lt zero_lt_one).mono
    fun i hi => exceptionalBound _ _ (nonempty_of_ratio hi)
  refine ⟨ht,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht₂
    (.of_forall fun _ => by positivity) (he.mono fun _ h => h.1),?_⟩
  have hx := ht₂.add h₂
  rw [zero_add] at hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx _
    (he.mono fun _ h => h.2.1)
  filter_upwards [h₁.eventually_const_lt zero_lt_one] with i hi
  apply div_nonneg _ hi.le
  exact sum_nonneg fun G hG => (finishBounds G G
    (target_mem.mp (mem_filter.mp hG).1).1 (Subset.refl _)).1.le

open Circle in
/-- The number of admissible targets is positive and independent restarts define a probability law. -/
theorem feasibleLaw (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) (he : Even (n*d)) :
    (targets n d).Nonempty ∧ 0 < successMass n d ∧ successMass n d ≤ 1 ∧
      ∑ G ∈ targets n d, finish G G / successMass n d = 1 := by
  have ht : (targets n d).Nonempty := by
    rcases hd.eq_or_lt with rfl|hd'
    · obtain ⟨m,hm⟩ := he
      exact card_pos.mp (Nat.cast_pos.mp ((pairings_pos m).trans_le
        (matching_count _ m (by omega))))
    let : NeZero n := ⟨by omega⟩
    have hp : d%2=1 → n%2=0 := by
      rw [Nat.even_mul,Nat.even_iff,Nat.even_iff] at he
      omega
    let g := Equiv.refl (Fin n)
    refine ⟨target g (relation d),target_mem.mpr ⟨target_simple _,?_⟩⟩
    intro v
    rw [target_degree g (loopless d) (symmetric d)]
    exact ring_degree hd' hn hp v
  obtain ⟨G,hG⟩ := ht
  have hs := (samplerProbability n d G hG).2.1
  refine ⟨⟨G,hG⟩,hs,success_le _ _,?_⟩
  simp only [div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ hs.ne'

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
#print axioms RegularOrders.pointEnvelope
#print axioms RegularOrders.rootUpper
#print axioms RegularOrders.farUpper
#print axioms RegularOrders.finiteSubcritical
#print axioms RegularOrders.relativeUniform
#print axioms RegularOrders.rootExtremeUpper
#print axioms RegularOrders.growingExtremeUpper
#print axioms RegularOrders.windowLower
#print axioms RegularOrders.criticalLower
#print axioms RegularOrders.rootExtremeLower
#print axioms RegularOrders.growingExtremeLower
#print axioms RegularOrders.denseExtremeLower
#print axioms RegularOrders.rootMaximum
#print axioms RegularOrders.growingMaximum
#print axioms RegularOrders.rootClique
#print axioms RegularOrders.growingClique
#print axioms RegularOrders.criticalTargets
#print axioms RegularOrders.supercriticalTargets
#print axioms RegularOrders.samplerProbability
#print axioms RegularOrders.exactMatching
#print axioms RegularOrders.finitePairFloor
#print axioms RegularOrders.relativeEvents
#print axioms RegularOrders.exceptionalBound
#print axioms RegularOrders.typicalRatios
#print axioms RegularOrders.feasibleLaw
