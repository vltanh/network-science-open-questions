module

public import RankTilt.Interactions

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {m D : ℕ} {H : V → Finset V}

theorem signed_le (e i f j : V) (t : ℕ) (π : Fin m ≃ V) :
    |signedTest e i f j t π| ≤ 1 := by
  have h (u v : V) : |present π t u - present π t v| ≤ 1 := by
    exact abs_sub_le_iff.mpr ⟨by linarith [present_le π t u,present_nonneg π t v],
      by linarith [present_le π t v,present_nonneg π t u]⟩
  rw [signedTest,abs_mul]
  exact (mul_le_mul (h e i) (h f j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem cross_bound (H : V → Finset V) (e i f j : V) :
    |crossSign H e i f j| ≤ 2 := by
  unfold crossSign
  rw [abs_le]
  constructor <;> linarith [tie_bounds H e f,tie_bounds H e j,tie_bounds H i f,tie_bounds H i j]

variable [Fintype V]

private theorem four_corner (h : pairModel D H) {x y z w : V → ℝ}
    (h₁ : x-y=z-w) (h₂ : x-z=y-w) :
    bilinear H x x / 2 - bilinear H y y / 2 - bilinear H z z / 2 + bilinear H w w / 2 =
      bilinear H (x-y) (x-z) := by
  calc
    _ = ((bilinear H x x - bilinear H y y) - (bilinear H z z - bilinear H w w)) / 2 := by ring
    _ = _ := by
      rw [bilinear_diff h,bilinear_diff h,← h₁]
      have ha := bilinear_sub' H x z (x-y)
      have hb := bilinear_sub' H y w (x-y)
      rw [← h₂] at hb
      linear_combination -ha/2 - hb/2

variable [DecidableEq V]

private theorem swapped_sum (e i : V) (hne : e ≠ i) (x g : V → ℝ) :
    (∑ v, (x v - x (Equiv.swap e i v))*g v) = (x e-x i)*(g e-g i) := by
  rw [← sum_subset (subset_univ ({e,i} : Finset V)) (f:=fun v =>
    (x v - x (Equiv.swap e i v)) * g v) (by
      intro v _ hv
      simp only [mem_insert,mem_singleton,not_or] at hv
      rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2,sub_self,zero_mul])]
  rw [sum_insert (by simp [hne]),sum_singleton,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

omit [Fintype V] in
private theorem corner_delta (e i f j : V) (h₃ : e ≠ f) (h₄ : e ≠ j)
    (h₅ : i ≠ f) (h₆ : i ≠ j) (x : V → ℝ) :
    x - (fun v => x (Equiv.swap e i v)) =
      (fun v => x (Equiv.swap f j v)) -
      (fun v => x (Equiv.swap f j (Equiv.swap e i v))) := by
  funext v
  simp only [Pi.sub_apply]
  by_cases h : v = e
  · subst v
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h₃ h₄,
      Equiv.swap_apply_of_ne_of_ne h₅ h₆]
  by_cases k : v = i
  · subst v
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne h₃ h₄,
      Equiv.swap_apply_of_ne_of_ne h₅ h₆]
  rw [Equiv.swap_apply_of_ne_of_ne h k,sub_self,sub_self]

private theorem pair_corner (h : pairModel D H) (e i f j : V) (h₁ : e ≠ i)
    (h₂ : f ≠ j) (h₃ : e ≠ f) (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j)
    (π : Fin m ≃ V) (t : ℕ) :
    mixed (relabel m (Equiv.swap e i)) (relabel m (Equiv.swap f j))
        (livePairs H t) π = crossSign H e i f j * signedTest e i f j t π := by
  let x := present π t
  let y := fun v => x (Equiv.swap e i v)
  let z := fun v => x (Equiv.swap f j v)
  let w := fun v => x (Equiv.swap f j (Equiv.swap e i v))
  have hx : x-y=z-w := corner_delta e i f j h₃ h₄ h₅ h₆ x
  have hy : x-z=y-w := by
    funext v
    have hh := congrFun hx v
    simp only [Pi.sub_apply] at *
    linarith
  have hrow (v : V) : (∑ u ∈ H v, (x-z) u) =
      (x f-x j)*(tie H v f-tie H v j) := by
    rw [tie_expand]
    exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (swapped_sum f j h₂ x (tie H v))
  apply (four_corner h hx hy).trans
  unfold bilinear
  simp only [hrow]
  simp only [Pi.sub_apply,y]
  rw [swapped_sum e i h₁ x (fun v => (x f-x j)*(tie H v f-tie H v j))]
  unfold crossSign signedTest x
  ring

/-- The mixed difference of the pair exponent is exactly a signed rank kernel. -/
theorem pairExchange {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ} {H : V → Finset V}
    (h : pairModel D H) (a : ℝ) (e i f j : V) (h₁ : e ≠ i) (h₂ : f ≠ j)
    (h₃ : e ≠ f) (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j) (π : Fin m ≃ V) :
    mixed (relabel m (Equiv.swap e i)) (relabel m (Equiv.swap f j))
        (pairExponent m H a) π =
      -a * crossSign H e i f j * ∑ t ∈ Ioc 0 m, signedTest e i f j t π / t := by
  let σ := relabel m (Equiv.swap e i)
  let τ := relabel m (Equiv.swap f j)
  calc
    _ = -a * ∑ t ∈ Ioc 0 m, mixed σ τ (livePairs H t) π / t := by
      simp only [mixed,pairExponent,sub_div,add_div,sum_sub_distrib,sum_add_distrib,σ,τ]
      ring
    _ = _ := by
      simp only [σ,τ,pair_corner h e i f j h₁ h₂ h₃ h₄ h₅ h₆ π,mul_div_assoc,← mul_sum,mul_assoc]


end RankTilt
