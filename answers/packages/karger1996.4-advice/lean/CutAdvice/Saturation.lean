module

public import CutAdvice.Shift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

private theorem volume {I : Type} [Fintype I] (i : I) (h : I → ℝ) (K D : ℝ) :
    value (port i K+h) D = K + (D+∑ j, h j) := by
  simp [value, port, sum_add_distrib]
  ring

/-- Equality at the two stars forces an internal flow. See `thm:both`. -/
theorem bothStars (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (h f g : I → ℝ) (K D v : ℝ)
    (ha : feasible w (port s K+h) (port t K+h) D r f g v)
    (hv : K+(D+∑ i, h i) ≤ value f v) :
    v = D ∧ f = port s K+h ∧ g = port t K+h ∧ sends w r s t K := by
  obtain ⟨hr,hw,hb,hz,hx,hy⟩ := ha
  have hq := sinkValue I r f g hr hb
  have he : value g v = value f v := by simp only [value, hq]
  obtain ⟨hd,hf⟩ := tightStar I _ _ _ _ hz hx (by rw [volume]; exact hv)
  have hg := (tightStar I _ _ _ _ hz hy (by rw [volume, he]; exact hv)).2
  refine ⟨hd,hf,hg,hr,hw,?_⟩
  intro i
  simpa [hf, hg] using hb i

/-- The internal restrictions at the prescribed value are exactly the old flows. See `thm:restriction`. -/
theorem equivalence (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (h : I → ℝ) (K D : ℝ)
    (ha : 0 ≤ K) (hb : ∀ i, 0 ≤ h i) (hc : 0 ≤ D) :
    sends w r s t K ↔ ∃ f g v, feasible w (port s K+h) (port t K+h) D r f g v ∧
       value f v = K+(D+∑ i, h i) := by
  constructor
  · rintro ⟨hr,hw,hj⟩
    have hp : ∀ (u i : I), |port u K i| ≤ port u K i := by
      intro u i
      exact le_of_eq (abs_of_nonneg (by unfold port; split <;> first | exact ha | exact le_rfl))
    have h0 : feasible w (port s K) (port t K) 0 r (port s K) (port t K) 0 :=
      ⟨hr,hw,hj,by simp,hp s,hp t⟩
    refine ⟨port s K+h,port t K+h,D,?_,volume s h K D⟩
    simpa using (lift I w r _ _ _ _ h _ _ D h0 hb hc).1
  · rintro ⟨f,g,v,hf,hv⟩
    exact (bothStars I w r s t h f g K D v hf hv.ge).2.2.2

end CutAdvice
