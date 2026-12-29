module

public import CutAdvice.Maxima

public section
open Finset
open CutAdvice
open scoped Classical

namespace CutAdviceChallenge

theorem parallelPath (u v b r : ℝ) (hf : v ≤ u) (hb : b ≤ r)
    (h : u + r ≤ v + b) : v = u ∧ b = r := by
  exact CutAdvice.parallelPath u v b r hf hb h

theorem height (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (i : I) (hd : x i + y i + ∑ j, w i j ≤ D/4) :
    3 * D / 8 ≤ offset w x y D i ∧
    x i + offset w x y D i + (y i + offset w x y D i) + (∑ j, w i j) = D := by
  exact CutAdvice.height I w x y D i hd

theorem awayValue (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (S : Finset I) :
    away w (x + offset w x y D) (y + offset w x y D) S =
    (S.card : ℝ) * D - ∑ i ∈ S, ∑ j ∈ S, w i j := by
  exact CutAdvice.awayValue I w x y D S

theorem stars (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (S : Finset I) (hs : S.Nonempty) (hd : 0 < D)
    (hw : ∀ i j, 0 ≤ w i j) (hz : ∀ i, w i i = 0)
    (hr : ∀ i, ∑ j, w i j ≤ D/4) :
    D ≤ away w (x + offset w x y D) (y + offset w x y D) S ∧
    (away w (x + offset w x y D) (y + offset w x y D) S = D ↔ S.card = 1) := by
  exact CutAdvice.stars I w x y D S hs hd hw hz hr

theorem translates (I : Type) [Fintype I] (w : I → I → ℝ) (x y h : I → ℝ)
    (z D : ℝ) (S : Finset I) :
    splitCost w (x+h) (y+h) (z+D) S = splitCost w x y z S + (D+∑ i, h i) := by
  exact CutAdvice.translates I w x y h z D S

theorem leafCuts (I : Type) [Fintype I] (w : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) :
    splitCost w (port s K) (port t K) 0 S = cross w S +
      (if s ∈ S then 0 else K) + (if t ∈ S then K else 0) := by
  exact CutAdvice.leafCuts I w s t K S

theorem terminalStars (I : Type) [Fintype I] (w : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) (h : I → ℝ) (D : ℝ)
    (hk : 0 < K) (hp : ∀ A : Finset I, A.Nonempty → A ≠ univ → 0 < cross w A)
    (hf : ∀ A : Finset I, s ∈ A → t ∉ A → K < cross w A) :
    (K+(D+∑ i, h i) ≤ splitCost w (port s K+h) (port t K+h) (0+D) S) ∧
    (splitCost w (port s K+h) (port t K+h) (0+D) S = K+(D+∑ i, h i)
      ↔ S = ∅ ∨ S = univ) := by
  exact CutAdvice.terminalStars I w s t K S h D hk hp hf

theorem lift (I : Type) [Fintype I] (w r : I → I → ℝ) (x y f g h : I → ℝ)
    (z v D : ℝ) (hf : feasible w x y z r f g v)
    (hh : ∀ i, 0 ≤ h i) (hd : 0 ≤ D) :
    feasible w (x+h) (y+h) (z+D) r (f+h) (g+h) (v+D) ∧
    value (f+h) (v+D) = value f v + (D+∑ i, h i) := by
  exact CutAdvice.lift I w r x y f g h z v D hf hh hd

theorem sinkValue (I : Type) [Fintype I] (r : I → I → ℝ) (f g : I → ℝ)
    (hs : skew r) (hb : balanced f g r) : ∑ i, f i = ∑ i, g i := by
  exact CutAdvice.sinkValue I r f g hs hb

theorem tightStar (I : Type) [Fintype I] (x f : I → ℝ) (z v : ℝ)
    (hz : |v| ≤ z) (hf : ∀ i, |f i| ≤ x i) (ht : value x z ≤ value f v) :
    v = z ∧ f = x := by
  exact CutAdvice.tightStar I x f z v hz hf ht

theorem bothStars (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (h f g : I → ℝ) (K D v : ℝ)
    (ha : feasible w (port s K+h) (port t K+h) D r f g v)
    (hv : K+(D+∑ i, h i) ≤ value f v) :
    v = D ∧ f = port s K+h ∧ g = port t K+h ∧ sends w r s t K := by
  exact CutAdvice.bothStars I w r s t h f g K D v ha hv

theorem equivalence (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (h : I → ℝ) (K D : ℝ)
    (ha : 0 ≤ K) (hb : ∀ i, 0 ≤ h i) (hc : 0 ≤ D) :
    sends w r s t K ↔ ∃ f g v, feasible w (port s K+h) (port t K+h) D r f g v ∧
       value f v = K+(D+∑ i, h i) := by
  exact CutAdvice.equivalence I w r s t h K D ha hb hc

theorem initial (I : Type) [Fintype I] (r : I → I → ℝ)
    (s : I) (p : I → ℝ)
    (hr : ∀ i j, 0 < r i j → p i < p j)
    (hd : ∀ i, i ≠ s → ∑ j, r i j ≤ 0) (hs : skew r) :
    ∀ i, r s i ≥ 0 := by
  exact CutAdvice.initial I r s p hr hd hs

theorem restore (I : Type) [Fintype I] (w r R : I → I → ℝ)
    (x y h f g F G : I → ℝ) (z D v V : ℝ)
    (ha : feasible w (x+h) (y+h) (z+D) r f g v)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : 0 ≤ z)
    (hs : skew R) (hb : balanced F G R)
    (hf : ∀ i, 0 ≤ F i ∧ trims (f i-h i) (F i))
    (hg : ∀ i, 0 ≤ G i ∧ trims (g i-h i) (G i))
    (hv : 0 ≤ V ∧ trims (v-D) V)
    (hr : ∀ i j, trims (r i j) (R i j))
    (he : value F V = value (f-h) (v-D)) :
    feasible w x y z R F G V ∧ value F V = value f v - (D+∑ i, h i) := by
  exact CutAdvice.restore I w r R x y h f g F G z D v V ha hx hy hz hs hb hf hg hv hr he

theorem crossBound (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) (hi : s ∈ S) (ho : t ∉ S)
    (hs : sends w r s t K) : K ≤ cross w S := by
  exact CutAdvice.crossBound I w r s t K S hi ho hs

theorem halfUnit (k c : ℤ) : (k : ℝ) - 1/2 < c ↔ k ≤ c := by
  exact CutAdvice.halfUnit k c

theorem returnValue (k m : ℤ) (hc : -(m : ℝ) ≤ -((k : ℝ)-1/2))
    (hu : m ≤ k) : m = k := by
  exact CutAdvice.returnValue k m hc hu

theorem pathProjection (I : Type) (U : I → Prop) (v : I → ℝ) (u : I)
    (r b : ℝ) (hr : 0 ≤ r) (hu : U u) (hb : b ≤ r) :
    (∀ i, U i → ∀ z : ℝ, -r ≤ z → z ≤ r → v i + z ≤ v u + b) ↔
    b = r ∧ ∀ i, U i → v i ≤ v u := by
  exact CutAdvice.pathProjection I U v u r b hr hu hb

theorem maximum (I : Type) [Fintype I] (w : I → I → ℝ)
    (x y h F G : I → ℝ) (z D V M : ℝ) (R : I → I → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hd : 0 ≤ D)
    (hmax : ∀ r f g v, feasible w (x+h) (y+h) (z+D) r f g v → value f v ≤ M)
    (hp : feasible w x y z R F G V ∧ value F V = M - (D + ∑ i, h i)) :
    feasible w x y z R F G V ∧
    ∀ r f g v, feasible w x y z r f g v → value f v ≤ value F V := by
  exact CutAdvice.maximum I w x y h F G z D V M R hh hd hmax hp

end CutAdviceChallenge
