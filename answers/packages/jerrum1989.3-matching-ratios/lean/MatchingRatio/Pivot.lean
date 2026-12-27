module

public import MatchingRatio.Direction

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I] [Fintype I]

variable {A : Finset (I → ℤ)} {δ : ℝ} {m : I} {x : I → ℝ}

def Feasible (A : Finset (I → ℤ)) (δ : ℝ) (x : I → ℝ) :=
  ∀ a ∈ A, value a x ≤ δ

def Blocked (A : Finset (I → ℤ)) (m : I) :=
  ∀ d : I → ℤ, d ≠ 0 → 0 ≤ d m → ∃ a ∈ A, 0 < a ⬝ᵥ d

omit [DecidableEq I] in
theorem pivot (f : Feasible A δ x) (b : Blocked A m) (d : I → ℤ) (ne : d ≠ 0)
    (pos : 0 ≤ d m) :
    ∃ t : ℝ, 0 ≤ t ∧ Feasible A δ (fun i => x i + t * d i) ∧
      ∃ a ∈ A, 0 < a ⬝ᵥ d ∧ value a (fun i => x i + t * d i) = δ := by
  classical
  let T := A.filter fun a => 0 < a ⬝ᵥ d
  obtain ⟨a,ha,plus⟩ := b d ne pos
  let cost := fun b' : I → ℤ => (δ - value b' x) / (b' ⬝ᵥ d : ℤ)
  obtain ⟨c,hc,best⟩ := exists_min_image T cost ⟨a,mem_filter.mpr ⟨ha,plus⟩⟩
  obtain ⟨ca,cp⟩ := mem_filter.mp hc
  have cpos : (0 : ℝ) < (c ⬝ᵥ d : ℤ) := by exact_mod_cast cp
  have pp : 0 ≤ cost c := div_nonneg (sub_nonneg.mpr (f _ ca)) cpos.le
  refine ⟨cost c,pp,?_,c,ca,cp,?_⟩
  · intro y hy
    rw [shift]
    by_cases yp : 0 < y ⬝ᵥ d
    · have t := (le_div_iff₀ (by exact_mod_cast yp : (0 : ℝ) < (y ⬝ᵥ d : ℤ))).mp
        (best _ (mem_filter.mpr ⟨hy,yp⟩))
      linarith
    have t : (↑(y ⬝ᵥ d : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp yp
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pp t)).trans (f y hy)
  rw [shift]
  unfold cost
  rw [div_mul_cancel₀ _ cpos.ne']
  ring

theorem saturate (f : Feasible A δ x) (b : Blocked A m) (S : Finset I) :
    ∃ (M : Matrix I I ℤ) (y : I → ℝ), M.det ≠ 0 ∧ Feasible A δ y ∧ x m ≤ y m ∧
      ∀ j ∈ S, M j ∈ A ∧ value (M j) y = δ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,x,by simp,f,le_rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,y,ind,fy,top,h⟩ := ih
    obtain ⟨d,dp,dn,zero,det⟩ := direction M ind i m
    obtain ⟨t,tp,g,a,ha,ap,tight⟩ := pivot fy b d dn dp
    refine ⟨M.updateRow i a,_,det _ ap,g,top.trans ?_,?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg tp (by exact_mod_cast dp))
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [updateRow_self]
      exact ⟨ha,tight⟩
    have ne : j ≠ i := fun eq => hi (eq ▸ hj)
    rw [updateRow_ne ne,shift,zero _ ne,Int.cast_zero,mul_zero,add_zero]
    exact h j hj

end MatchingRatio.Linear
