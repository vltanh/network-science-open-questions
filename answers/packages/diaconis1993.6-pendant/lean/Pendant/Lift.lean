module

public import Pendant.Linear

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma additive_change (g : V → ℝ) {i j : V} {A : Finset V}
    (hi : i ∈ A) (hj : j ∉ A) :
    (∑ z ∈ A, g z) - (∑ z ∈ insert j (A.erase i), g z) = g i - g j := by
  have h := sum_insert (f := g) (notMem_erase i A)
  rw [insert_erase hi] at h
  have hj' : j ∉ A.erase i := fun p => hj (mem_of_mem_erase p)
  rw [h,sum_insert hj',add_sub_add_right_eq_sub]

private lemma additive_edge (r : ℕ) (g : V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (i j : V) :
    let F := fun A : Finset V => ∑ z ∈ A, g z
    let b := projectionScale V r * siteCount V r
    siteTotal r F i - siteTotal r F j = b*(g i-g j) ∧
      moveEnergy r F i j = b*(g i-g j)^2 := by
  dsimp only
  by_cases hij : i = j
  · simp [hij,moveEnergy_self]
  have h (A : Finset V) (ha : A ∈ (layer V r).filter (fun A => i ∈ A ∧ j ∉ A)) :=
    additive_change g (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
  rw [site_difference,moveEnergy,sum_congr rfl h,sum_congr rfl
    (fun A ha => congrArg (fun u => u^2) (h A ha))]
  simp only [sum_const,nsmul_eq_mul,moving_card r hr hn i j hij,and_self]

/-- The additive lift scales the squared norm and the energy equally. See `lem:linear`. -/
theorem additiveLift {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (r : ℕ) (g : V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V) (hg : ∑ i, g i = 0) :
    let F := fun A : Finset V => ∑ i ∈ A, g i
    let b := projectionScale V r * siteCount V r
    (∑ A ∈ layer V r, F A) = 0 ∧
    (∑ A ∈ layer V r, F A^2) = b * (∑ i, g i^2) ∧
    weightedExclusion w r F = b * weightedVertex w g := by
  let F := fun A : Finset V => ∑ i ∈ A, g i
  let b := projectionScale V r * siteCount V r
  have hz : (∑ A ∈ layer V r, F A) = 0 := by
    have h := site_sum r (fun _ => 1) g
    simp only [siteTotal,sum_const,nsmul_eq_mul,mul_one,site_card r hr,← sum_mul,hg,
      zero_mul] at h
    exact h.symm
  refine ⟨hz,?_,?_⟩
  · obtain ⟨j⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
    let c := siteTotal r F j - b*g j
    have he (i : V) : siteTotal r F i = b*g i + c := by
      have hx : siteTotal r F i - siteTotal r F j = b*(g i-g j) :=
        (additive_edge r g hr hn i j).1
      unfold c
      linarith only [hx]
    calc
      _ = ∑ i, g i * siteTotal r F i := by
        rw [site_sum]
        exact sum_congr rfl fun A _ => (sq (F A))
      _ = b*(∑ i, g i^2) + (∑ i,g i)*c := by
        rw [mul_sum,sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [he]; ring
      _ = _ := by rw [hg,zero_mul,add_zero]
  · rw [weightedExclusion,weightedVertex,rateEnergy,rateEnergy,← mul_div_assoc,mul_sum]
    apply congrArg (· / (2:ℝ))
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    exact ((congrArg (w i j * ·) (additive_edge r g hr hn i j).2).trans (mul_left_comm ..))

end Pendant
