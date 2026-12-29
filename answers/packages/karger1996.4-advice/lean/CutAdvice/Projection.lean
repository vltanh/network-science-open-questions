module

public import CutAdvice.Saturation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

/-- A source has no incoming positive edge in a ranked support. See `lem:initial`. -/
theorem initial (I : Type) [Fintype I] (r : I → I → ℝ)
    (s : I) (p : I → ℝ)
    (hr : ∀ i j, 0 < r i j → p i < p j)
    (hd : ∀ i, i ≠ s → ∑ j, r i j ≤ 0) (hs : skew r) :
    ∀ i, r s i ≥ 0 := by
  intro i
  by_contra! h
  have hi : 0 < r i s := by rw [hs i s]; linarith
  let A := univ.filter fun a => ∃ b, 0 < r a b
  have hm : i ∈ A := mem_filter.mpr ⟨mem_univ i,s,hi⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image A p ⟨i,hm⟩
  obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
  have hne : a ≠ s := fun e => by
    have hl : p a < p s := lt_of_le_of_lt (hmin _ hm) (hr i s hi)
    exact (ne_of_lt hl) (congrArg p e)
  have hh : ∀ j ∈ univ, 0 ≤ r a j := by
    intro j _
    by_contra! hj
    have hp : 0 < r j a := by rw [hs j a]; linarith
    have hm' : j ∈ A := mem_filter.mpr ⟨mem_univ j,a,hp⟩
    exact (not_lt.mpr (hmin _ hm')) (hr j a hp)
  have hsum := sum_lt_sum hh ⟨b,mem_univ b,hb⟩
  rw [sum_const_zero] at hsum
  exact not_lt.mpr (hd a hne) hsum

/-- After subtraction and cancellation the capacity bounds and original value hold. See `thm:restore`. -/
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
  obtain ⟨_,hw,_,hv',hf',hg'⟩ := ha
  have keep : ∀ a b c d : ℝ, |a| ≤ b+d → 0 ≤ b → 0 ≤ c ∧ trims (a-d) c →
      |c| ≤ b := by
    intro a b c d ha h0 hc
    rw [abs_of_nonneg hc.1]
    exact le_trans hc.2.2 (max_le (by linarith [(abs_le.mp ha).2]) h0)
  refine ⟨⟨hs,?_,hb,keep v z V D hv' hz hv,
    fun i => keep _ _ _ _ (hf' i) (hx i) (hf i),
    fun i => keep _ _ _ _ (hg' i) (hy i) (hg i)⟩,?_⟩
  · intro i j
    have h0 := le_trans (abs_nonneg _) (hw i j)
    have h := abs_le.mp (hw i j)
    exact abs_le.mpr ⟨le_trans (le_min h.1 (neg_nonpos.mpr h0)) (hr i j).1,
      le_trans (hr i j).2 (max_le h.2 h0)⟩
  · rw [he]
    simp only [value, Pi.sub_apply, sum_sub_distrib]
    ring

end CutAdvice
