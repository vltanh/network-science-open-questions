module

public import Cooling.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Cooling


variable {V : Type} [Fintype V]

/-- The Gibbs weights increase under cooling and satisfy detailed balance for neighbor moves. See `lem:metropolis`. -/
theorem metropolis {V : Type} (h : V → ℝ) (x y : V) (β γ H : ℝ)
    (cool : β ≤ γ) (cap : h x ≤ H) :
    mass β H h x ≤ mass γ H h x ∧
    mass β H h x * accept β h x y = mass β H h y * accept β h y x := by
  unfold mass accept
  rw [← Real.exp_add,← Real.exp_add]
  refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right cool (sub_nonneg.mpr cap)),?_⟩
  apply congrArg Real.exp
  rcases le_total (h x) (h y) with l|l
  · rw [max_eq_right (sub_nonneg.mpr l),max_eq_left (sub_nonpos.mpr l)]
    ring
  rw [max_eq_left (sub_nonpos.mpr l),max_eq_right (sub_nonneg.mpr l)]
  ring

omit [Fintype V] in
private lemma lower (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (m : ℝ) (small : ∀ x, 0 < f x → m ≤ f x) (x y : V) :
    min (f x) (f y) = min (f x - m * bit (fun z => 0 < f z) x)
      (f y - m * bit (fun z => 0 < f z) y) +
      m * min (bit (fun z => 0 < f z) x) (bit (fun z => 0 < f z) y) := by
  by_cases i : 0 < f x
  · by_cases j : 0 < f y
    · simp [bit,i,j,min_sub_sub_right]
    · have z := le_antisymm (not_lt.mp j) (hf y)
      simp [bit,i,z,min_eq_right i.le,min_eq_right (sub_nonneg.mpr (small x i))]
  have z := le_antisymm (not_lt.mp i) (hf x)
  by_cases j : 0 < f y
  · simp [bit,j,z,min_eq_left j.le,min_eq_left (sub_nonneg.mpr (small y j))]
  have v := le_antisymm (not_lt.mp j) (hf y)
  simp [bit,v,z]

/-- Apply the cut bound to successive levels of a nonnegative function. See `lem:layers`. -/
theorem layers {V : Type} [Fintype V] {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    stay w K f ≤ (1-a) * mean w f := by
  suffices e : ∀ S : Finset V, ∀ g : V → ℝ, (∀ x, 0 ≤ g x) → (∀ x, x ∈ S ↔ 0 < g x) →
      stay w K g ≤ (1-a) * mean w g by
    exact e (univ.filter (fun x => 0 < f x)) f hf (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro g hg eq
    by_cases p : S.Nonempty
    · obtain ⟨x,hx,k⟩ := exists_min_image S g p
      let b := bit (fun x => 0 < g x)
      let u := fun z => g z - g x * b z
      have hu (y : V) : 0 ≤ u y := by
        by_cases i : 0 < g y
        · simpa [u,b,bit,i] using k y ((eq y).mpr i)
        simpa [u,b,bit,i] using hg y
      let T := univ.filter (fun y => 0 < u y)
      have st : T ⊂ S := by
        apply (ssubset_iff_of_subset ?_).mpr
        · exact ⟨x,hx,by simp [T,u,b,bit,(eq x).mp hx]⟩
        intro y hy
        rw [eq]
        by_contra nn
        exact (show ¬ 0 < u y by simp [u,b,bit,nn]) (mem_filter.mp hy).2
      have c := ih T st u hu (by simp [T])
      have q : stay w K g = stay w K u + g x * stay w K b := by
        simp only [stay,flux,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        have l : min (g i) (g j) = min (u i) (u j) + g x * min (b i) (b j) :=
          lower g hg (g x) (fun z h => k z ((eq z).mpr h)) i j
        rw [l]
        ring
      have v : mean w g = mean w u + g x * mean w b := by
        simp only [mean,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        dsimp [u]
        ring
      rw [q,v]
      exact (add_le_add c (mul_le_mul_of_nonneg_left (h.cut _) (hg x))).trans_eq (by dsimp [b]; ring)
    · have z : g = fun _ => 0 := by
        funext x
        exact le_antisymm (le_of_not_gt fun v => p ⟨x,(eq x).mpr v⟩) (hg x)
      simp [z,stay,flux,mean]

end Cooling
