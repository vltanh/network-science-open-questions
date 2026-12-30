module

public import FiberBound.CartesianLaws
public import FiberBound.ProductLaws
public import FiberBound.CubicWitness

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

namespace Cartesian

variable {V G : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

lemma realize [Countable V] (he : cayley R e S) {d : ℕ} {a b : ℝ}
    (hs : S.card = d) (hn : a < d) (ha : IsLUB (finiteScores R) a)
    (hb : IsLUB (lawScores R e) b) : realized d a b := by
  subst d
  exact ⟨V,G,inferInstance,he.infinite ha hn,inferInstance,R,e,S,he,rfl,hn,
    (isoperimetry _ _ _ he _).mp ha,ha,bond_lub he hb⟩

end Cartesian

/-- Equation (5) `thm:productThresholds`.
Cartesian product degrees and suprema for the specified factors. -/
theorem productThresholds {G V H W : Type} [Group G] [Group H] [Countable V] [Countable W]
    (R : V → V → Prop) (U : W → W → Prop) (e : G ≃ V) (f : H ≃ W) (S : Finset G) (T : Finset H)
    (he : cayley R e S) (hf : cayley U f T) (a b c d : ℝ)
    (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (hc : IsLUB (finiteScores U) c) (hd : IsLUB (bondScores U f T) d) :
    let P := fun x y : V × W => (R x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ U x.2 y.2)
    let J := (S ×ˢ ({1} : Finset H)) ∪ (({1} : Finset G) ×ˢ T)
    cayley P (e.prodCongr f) J ∧ J.card = S.card + T.card ∧
    IsLUB (finiteScores P) (a+c) ∧ IsLUB (bondScores P (e.prodCongr f) J) (b+d) := by
  exact ⟨Cartesian.model he hf, Cartesian.card_generators he.1 T, Cartesian.finite_lub he hf ha hc,
    bond_lub (Cartesian.model he hf) (Cartesian.law_lub he hf
      (Cartesian.partition_lub he hb) (Cartesian.partition_lub hf hd))⟩

/-- Theorem E `thm:addThresholds`.
Realizable threshold triples add by Cartesian products. -/
theorem addThresholds (d d' : ℕ) (a b a' b' : ℝ)
    (h : realized d a b) (h' : realized d' a' b') :
    realized (d+d') (a+a') (b+b') := by
  obtain ⟨V,G,v,_,g,R,e,S,he,hs,hn,_,ha,hb⟩ := h
  obtain ⟨W,H,w,_,k,U,f,T,hf,ht,hn',_,ha',hb'⟩ := h'
  refine Cartesian.realize (Cartesian.model he hf) ?_ ?_
    (Cartesian.finite_lub he hf ha ha') (Cartesian.law_lub he hf
      (Cartesian.partition_lub he hb) (Cartesian.partition_lub hf hb'))
  · rw [Cartesian.card_generators he.1,hs,ht]
  · rw [Nat.cast_add]
    exact add_lt_add hn hn'

namespace Cartesian

/-- A clique of order k+1 adds k to both thresholds and to the degree. -/
lemma pad {d : ℕ} {a b : ℝ} (h : realized d a b) (k : ℕ) :
    realized (d+k) (a+k) (b+k) := by
  obtain ⟨V,G,v,_,g,R,e,S,he,hs,hn,_,ha,hb⟩ := h
  let H := Multiplicative (ZMod (k+1))
  have hc : Fintype.card H = k+1 := by simp [H,ZMod.card]
  refine realize (Clique.model he H) ?_ ?_
    (Clique.score_limit he _ hc ha) (Clique.law_limit he _ hc (partition_lub he hb))
  · rw [Clique.card_generators,hs,hc,Nat.add_sub_cancel]
  · rw [Nat.cast_add]
    exact add_lt_add_left hn _

lemma copies {d : ℕ} {a b : ℝ} (h : realized d a b) (m : ℕ) (hm : 0 < m) :
    realized (m*d) (m*a) (m*b) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with h₀|h₀
    · simpa [h₀] using h
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact addThresholds _ _ _ _ _ _ (ih h₀) h

lemma cubic : realized 3 (27/11) (12/5) := by
  obtain ⟨hc,hi,G,g,e,S,he,hs,hglb,ha,hb,_⟩ := Cubic.degreeThree
  refine ⟨Cubic.Corner,G,hc,hi,g,Cubic.joined,e,S,he.1,hs,by norm_num,?_,ha,hb⟩
  norm_num
  exact hglb

end Cartesian

/-- Equation (6) `thm:everyDegreeGap`.
A uniform positive gap is possible at every degree starting at three. -/
theorem everyDegreeGap (d : ℕ) (hd : 3 ≤ d) :
    realized d ((d:ℝ)-6/11) ((d:ℝ)-3/5) := by
  have h := Cartesian.pad Cartesian.cubic (d-3)
  rw [Nat.add_sub_of_le hd,Nat.cast_sub hd] at h
  convert h using 1 <;> push_cast <;> ring

end FiberBound
