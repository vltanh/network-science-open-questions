module

public import ReceiverTest.Defs
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

abbrev Cell := ℕ × Bool × Bool

def clip (p : ℝ) : unitInterval :=
  ⟨min 1 (max 0 p), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

def toss (p : ℝ) := bernoulliMeasure true false (clip p)

instance (p : ℝ) : IsProbabilityMeasure (toss p) := by unfold toss; infer_instance

lemma toss_prob {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : (toss p).real {true} = p := by
  unfold toss
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
  simp [clip,max_eq_right hp,min_eq_right hp']

def chance (x : ℝ) := 1-Real.exp (-x)
def selectProb (x p : ℝ) :=
  if p ≤ chance x then p/chance x else (p-chance x)/(1-chance x)

def draw (x p q : ℝ) : Measure Cell :=
  (poissonMeasure x.toNNReal).prod ((toss (selectProb x p)).prod (toss q))

instance (x p q : ℝ) : IsProbabilityMeasure (draw x p q) := by unfold draw; infer_instance

def direct (x p : ℝ) (u : Cell) : Bool :=
  if p ≤ chance x then decide (u.1 ≠ 0) && u.2.1 else decide (u.1 ≠ 0) || u.2.1

lemma draw_count (x p q : ℝ) : (draw x p q).map Prod.fst = poissonMeasure x.toNNReal := by
  simp [draw]

lemma draw_rare (x p q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (draw x p q).real {u | u.2.2 = true} = q := by
  have he : {u : Cell | u.2.2 = true} =
      Set.univ ×ˢ (Set.univ ×ˢ ({true} : Set Bool)) := by ext; simp
  rw [he, draw, measureReal_prod_prod, measureReal_prod_prod, toss_prob hq hq']
  rw [probReal_univ,probReal_univ,one_mul,one_mul]

lemma direct_law (x p q : ℝ) (hx : 0 < x) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (draw x p q).real {u | direct x p u = true} = p ∧
    (draw x p q).real {u | direct x p u = true ∧ u.1 = 0} = max 0 (p-chance x) := by
  have h₀ : 0 < chance x := by
    unfold chance
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have h₁ : 0 < 1-chance x := by
    rw [chance,sub_sub_cancel]
    positivity
  have hz : (poissonMeasure x.toNNReal).real {0} = 1-chance x := by
    simp [poissonMeasure_real_singleton, Real.coe_toNNReal _ hx.le,chance]
  have hz' : (poissonMeasure x.toNNReal).real ({0} : Set ℕ)ᶜ = chance x := by
    rw [measureReal_compl (measurableSet_singleton _),hz,probReal_univ,sub_sub_cancel]
  by_cases h : p ≤ chance x
  · have ht : (toss (selectProb x p)).real {true} = p/chance x := by
      rw [selectProb,ite_eq_left h]
      exact toss_prob (by positivity) ((div_le_one h₀).mpr h)
    have he : {u | direct x p u = true} =
        ({0} : Set ℕ)ᶜ ×ˢ (({true} : Set Bool) ×ˢ Set.univ) := by ext; simp [direct,h]
    have he' : {u | direct x p u = true ∧ u.1 = 0} = ∅ := by
      ext; simp [direct,h]; tauto
    rw [he,he',draw,measureReal_prod_prod,measureReal_prod_prod,hz',ht,probReal_univ,mul_one,
      mul_div_cancel₀ _ h₀.ne',max_eq_left (sub_nonpos.mpr h)]
    simp
  · have ht : (toss (selectProb x p)).real {true} = (p-chance x)/(1-chance x) := by
      rw [selectProb,ite_eq_right h]
      exact toss_prob (div_nonneg (by linarith) h₁.le) ((div_le_one h₁).mpr (by linarith))
    let S := ({0} : Set ℕ) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ : Set Bool))
    let T := ({0} : Set ℕ)ᶜ ×ˢ (Set.univ : Set (Bool × Bool))
    have he : {u | direct x p u = true} = T ∪ S := by
      ext; simp [direct,h,S,T]; tauto
    have he' : {u | direct x p u = true ∧ u.1 = 0} = S := by
      ext; simp [direct,h,S]; tauto
    have hs : (draw x p q).real S = p-chance x := by
      rw [draw,measureReal_prod_prod,measureReal_prod_prod,hz,ht,probReal_univ,mul_one,
        mul_div_cancel₀ _ h₁.ne']
    have ht' : (draw x p q).real T = chance x := by
      rw [draw,measureReal_prod_prod,hz',probReal_univ,mul_one]
    have hd : Disjoint T S := by
      rw [Set.disjoint_left]
      intro u hu hu'
      exact hu.1 hu'.1
    rw [he,he',measureReal_union hd (Set.to_countable S).measurableSet,hs,ht',
      max_eq_right (by linarith : 0 ≤ p-chance x)]
    exact ⟨by ring,rfl⟩

end Matching

end ReceiverTest
