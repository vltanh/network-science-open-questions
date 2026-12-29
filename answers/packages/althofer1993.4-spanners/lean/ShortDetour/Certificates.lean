module

public import ShortDetour.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShortDetour



/-- Comparison of the lengths of a path. See `lem:costs`. -/
theorem costs {E : Type} (X W : E → ℝ) (a b : ℝ)
    (ha : ∀ i, a * X i ≤ W i) (hb : ∀ i, W i ≤ b * X i) (P : List E) :
    a * cost X P ≤ cost W P ∧ cost W P ≤ b * cost X P := by
  induction P with
  | nil => simp [cost]
  | cons i P ih =>
    simp only [cost, List.map_cons, List.sum_cons, mul_add] at *
    exact ⟨add_le_add (ha i) ih.1, add_le_add (hb i) ih.2⟩

/-- Mandatory edges under a change of lengths. See `thm:necessity`. -/
theorem necessity {E : Type} (paths : E → Set (List E)) (X W : E → ℝ) (a b t q : ℝ)
    (ha : ∀ i, a * X i ≤ W i) (hb : ∀ i, W i ≤ b * X i)
    (hp : 0 < a) (ht : 0 ≤ t) (hq : a*q = t*b)
    (H : E → Prop) (hw : works paths W t H) (e : E) (hf : forced paths X q e) :
    H e := by
  rcases hw e with h|⟨P,hP,_,he⟩
  · exact h
  · have h := mul_lt_mul_of_pos_left (hf P hP) hp
    rw [← mul_assoc, hq, mul_assoc] at h
    exact False.elim (not_le.mpr h (((costs X W a b ha hb P).1.trans he).trans
      (mul_le_mul_of_nonneg_left (hb e) ht)))

/-- Sufficiency of the retained set. See `thm:construction`. -/
theorem construction {E : Type} (paths : E → Set (List E)) (X W : E → ℝ) (a b t q z : ℝ)
    (ha : ∀ i, a * X i ≤ W i) (hb : ∀ i, W i ≤ b * X i)
    (hp : 0 ≤ b) (ht : 0 ≤ t) (hq : b*q = t*a) :
    works paths W t (keep paths X q z) := by
  intro e
  by_cases h : keep paths X q z e
  · exact Or.inl h
  right
  unfold keep at h
  push Not at h
  obtain ⟨_,P,hP,hz,he⟩ := h
  refine ⟨P,hP,fun i hi => Or.inl (hz i hi), ?_⟩
  apply (costs X W a b ha hb P).2.trans
  apply (mul_le_mul_of_nonneg_left he hp).trans
  rw [← mul_assoc, hq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha e) ht

/-- A retained optional edge above the threshold has a detour using a long edge. See `lem:excess`. -/
theorem excess {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q z : ℝ)
    (e : E) (hk : keep paths X q z e) (hf : ¬ forced paths X q e) :
    X e ≤ z ∨ ∃ P ∈ paths e, cost X P ≤ q * X e ∧ ¬ short X z P := by
  rcases hk with h|h
  · exact Or.inl h
  unfold forced at hf
  push Not at hf
  obtain ⟨P,hP,he⟩ := hf
  exact Or.inr ⟨P,hP,he,fun hi => not_lt.mpr he (h P hP hi)⟩

/-- The exceptional detour can be taken below the prescribed distance cap. See `thm:witness`. -/
theorem witness {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q z T : ℝ)
    (e : E) (hk : keep paths X q z e) (hf : ¬ forced paths X q e)
    (hz : z < X e) (hd : ∃ P ∈ paths e, cost X P ≤ T) :
    ∃ P ∈ paths e, cost X P ≤ T ∧ ¬ short X z P := by
  rcases excess paths X q z e hk hf with h|⟨P,hP,he,hl⟩
  · exact False.elim (not_le.mpr hz h)
  by_cases h : q * X e ≤ T
  · exact ⟨P,hP,he.trans h,hl⟩
  obtain ⟨P',hP',he'⟩ := hd
  exact ⟨P',hP',he',fun hi =>
    h (le_trans (le_of_lt ((Or.resolve_left hk (not_le.mpr hz)) P' hP' hi)) he')⟩

end ShortDetour
