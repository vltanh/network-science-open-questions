import EdgeOrders.Model
import EdgeOrders.Terminal
import EdgeOrders.Deficit
import EdgeOrders.Sampler
import RankTilt.Displacement
import RankTilt.Normalizer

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


def graphEstimate : Prop := ∀ (G : Finset (V × V)) (d : ℕ) (_hg : simple G) (_hr : regular G d)
    (_hd : 1 ≤ d) (_hm : 3 ≤ G.card) (_hs : d^2 ≤ G.card)
    (V₀ R S : ℕ → ℝ) (_h : estimates G d V₀ R S),
    |Real.log ((∑ π, Real.exp (exponent G 0 π)) / G.card.factorial) - centralTerm G.card d| ≤
      totalError G.card d V₀ R S

def lawFromLocal : Prop := ∀ (T : Finset (Finset (V × V))) (m d : ℕ)
    (_hd : 1 ≤ d) (_hm : 3 ≤ m) (_hs : d^2 ≤ m)
    (V₀ R S : ℕ → ℝ) (_ht : T.Nonempty)
    (_h : ∀ G ∈ T, simple G ∧ regular G d ∧ G.card = m ∧ estimates G d V₀ R S)
    (B : Finset (Finset (V × V))) (_hb : B ⊆ T),
    (T.card : ℝ) * lower m d (Fintype.card V) V₀ R S ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤
      1 - (T.card : ℝ) * lower m d (Fintype.card V) V₀ R S

end RegularOrders

#print axioms RegularOrders.graphPins
#print axioms RegularOrders.graphTail
#print axioms RegularOrders.graphFloor
