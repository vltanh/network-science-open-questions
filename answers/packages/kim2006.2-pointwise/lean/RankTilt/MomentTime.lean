module

public import RankTilt.SiteForms

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m ℓ D h t : ℕ} [Nonempty (Fin m ≃ V)]
variable {J H L R : V → Finset V} {E : ℝ}

private theorem uniform_cost (hm : 0 < m) (ht : t ∈ Ioc 0 m) (hu : liveUniform m V)
    (F : (Fin m ≃ V) → ℝ) (P : (Fin m ≃ V) → Prop)
    (g : (Fin m ≃ V) → ℝ) (f : Finset V → ℝ) (hf : ∀ S, 0 ≤ f S)
    (hp : ∀ π, P π → Real.exp (g π) = f (sites (block m) π t))
    (hb : bern ((t:ℝ)/m) univ f ≤ Real.exp E) :
    mean F 0 (fun π => if P π then Real.exp (g π) else 0) ≤
      ((m:ℝ)+1)*Real.exp E := by
  have hx (π : Fin m ≃ V) : (if P π then Real.exp (g π) else 0) ≤
      f (sites (block m) π t) := by
    split
    · exact (hp π ‹P π›).le
    exact hf _
  refine (mean_mono F 0 hx).trans ?_
  rw [mean_zero,hu _ (mem_Ioc.mp ht).2]
  exact (subsetConditioning hm regime_card (mem_Ioc.mp ht).2 f hf).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem quadRegime.neg {A D K p b : ℝ} (h : quadRegime A D K p b) :
    quadRegime A D K p (-b) := by
  simpa only [quadRegime,abs_neg,neg_sq] using h

private theorem pair_moment (hm : 0 < m) (ht : t ∈ Ioc 0 m) (hu : liveUniform m V)
    (hH : pairModel (2*ℓ) H) (F : (Fin m ≃ V) → ℝ) (b : ℝ)
    (hr : quadRegime 1 (2*ℓ) (absLoad m (2*ℓ) t) ((t:ℝ)/m) b)
    (hc : 256*b^2*((t:ℝ)/m)^2*1*(2*ℓ)*m ≤ E) :
    mean F 0 (fun π => if controlled ℓ D h H J π then
      Real.exp (b*pairComponent H t π) else 0) ≤ ((m:ℝ)+1)*Real.exp E := by
  have hb : ∀ i j, |pairForm H i j| ≤ contact H 1 i j := by
    intro i j
    unfold pairForm contact tie
    split <;> norm_num
  have hM : boundedMatrix (contact H 1) 1 (2*ℓ) := by
    simpa using contact_bound (a:=1) zero_le_one (fun i => (hH.1 i).le) hH.2.2
  have hh := quadraticBound hM hb hr univ
  rw [show Fintype.card V = m from regime_card] at hh
  refine uniform_cost hm ht hu F (controlled ℓ D h H J) (fun π => b*pairComponent H t π)
    _ (fun S => by split <;> positivity) ?_ (hh.trans (Real.exp_le_exp.mpr hc))
  intro π hπ
  have hh' := contact_tame (a:=1) zero_le_one (fun i => (hH.1 i).le) hπ.1 ht
  rw [one_mul] at hh'
  rw [ite_eq_left hh',pair_form hH]

private theorem gated_moment (hm : 0 < m) (ht : t ∈ Ioc 0 m) (hu : liveUniform m V)
    (hH : pairSplit ℓ H L R) (hJ : contactModel D J L R) (F : (Fin m ≃ V) → ℝ) (b : ℝ)
    (hr : quadRegime 4 (4*D) (4*absLoad m D t) ((t:ℝ)/m) (8*b))
    (hc : 256*(8*b)^2*((t:ℝ)/m)^2*4*(4*D)*m ≤ E) :
    mean F 0 (fun π => if controlled ℓ D h H J π then
      Real.exp (b*gated L R t π) else 0) ≤ ((m:ℝ)+1)*Real.exp E := by
  have hM := contact_bound (a:=4) (by norm_num) hJ.1 hJ.2.1
  have hh := outerBound hM (opposite_model hH hJ) hr
  rw [show Fintype.card V = m from regime_card] at hh
  refine uniform_cost hm ht hu F (controlled ℓ D h H J) (fun π => b*gated L R t π)
    _ (fun S => by split <;> positivity) ?_ (hh.trans (Real.exp_le_exp.mpr hc))
  intro π hπ
  have hh' := contact_tame (a:=4) (by norm_num) hJ.1 hπ.2.1 ht
  rw [ite_eq_left hh',gated_form]

private theorem exp_pair (a b x y : ℝ) :
    Real.exp (x*|a| + y*|b|) ≤ Real.exp (2*x*a) + Real.exp (-(2*x)*a) +
      (Real.exp (2*y*b) + Real.exp (-(2*y)*b)) := by
  have he (a x : ℝ) : Real.exp (2*(x*|a|)) ≤ Real.exp (2*x*a) + Real.exp (-(2*x)*a) := by
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha,←mul_assoc]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos ha,show 2*(x * -a) = -(2*x)*a by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  apply le_trans _ (add_le_add (he a x) (he b y))
  rcases le_total (x*|a|) (y*|b|) with h'|h'
  · exact (Real.exp_le_exp.mpr (by linarith : x*|a|+y*|b| ≤ 2*(y*|b|))).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  exact (Real.exp_le_exp.mpr (by linarith : x*|a|+y*|b| ≤ 2*(x*|a|))).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- Joint exponential control of the absolute pair and gated terms at one time. -/
theorem oneMoment {V : Type} [Fintype V] {m ℓ D h t : ℕ} [Nonempty (Fin m ≃ V)]
    {H J L R : V → Finset V} {x y E : ℝ} (hm : 0 < m) (ht : t ∈ Ioc 0 m)
    (hH : pairSplit ℓ H L R) (hJ : contactModel D J L R)
    (hu : liveUniform m V) (hr : momentRegime m ℓ D t x y E)
    (F : (Fin m ≃ V) → ℝ) :
    mean F 0 (fun π => if controlled ℓ D h H J π then
      Real.exp (x*|pairComponent H t π| + y*|gated L R t π|) else 0) ≤
        4*((m:ℝ)+1)*Real.exp E := by
  obtain ⟨hp,ho,cp,co⟩ := hr
  have h₁ := pair_moment (h:=h) (D:=D) (J:=J) hm ht hu hH.1 F _ hp cp
  have h₂ := pair_moment (h:=h) (D:=D) (J:=J) hm ht hu hH.1 F _ hp.neg
    (E:=E) (by rw [neg_sq]; exact cp)
  rw [show 16*y = 8*(2*y) by ring] at ho co
  have h₃ := gated_moment (h:=h) hm ht hu hH hJ F _ ho co
  have h₄ := gated_moment (h:=h) hm ht hu hH hJ F (-(2*y))
    (by rw [mul_neg]; exact ho.neg) (E:=E) (by rw [mul_neg,neg_sq]; exact co)
  have h' := add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)
  rw [←mean_add,←mean_add,←mean_add] at h'
  refine le_trans ?_ (h'.trans_eq (by ring))
  refine mean_mono F 0 (fun π => ?_)
  split
  · exact exp_pair _ _ _ _
  simp

end RankTilt
