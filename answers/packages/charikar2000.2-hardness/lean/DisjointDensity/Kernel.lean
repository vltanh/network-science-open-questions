module

public import DisjointDensity.Bounds
public import DisjointDensity.Round

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type} [Fintype V]

theorem form_flip {H : Kernel V} (hs : ∀ i j, H i j = H j i) (x y : V → ℝ) :
    form H x y = form H y x := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs, mul_comm (x j)]

omit [Fintype V] in
theorem rectangle_flip {H : Kernel V} (hs : ∀ i j, H i j = H j i) (S T : Finset V) :
    rectangle H S T = rectangle H T S := by
  unfold rectangle
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs j i

theorem sum_mark (S : Finset V) : ∑ i, mark S i = (#S : ℝ) := by
  simp [mark]

theorem form_one {H : Kernel V} (hH : Stochastic H) (f : V → ℝ) :
    form H f (fun _ => 1) = ∑ i, f i := by
  simp only [form, mul_one, ← sum_mul, hH.2.2, one_mul]

omit [Fintype V] in
private theorem alternatives (S T : Finset V) (h : Disjoint S T) (i : V) :
    (mark S i = 1 ∧ mark T i = 0) ∨
    (mark S i = 0 ∧ mark T i = 1) ∨
    (mark S i = 0 ∧ mark T i = 0) := by
  by_cases hi : i ∈ S
  · exact Or.inl (by simp [mark, hi, disjoint_left.mp h hi])
  · by_cases hj : i ∈ T <;> simp [mark, hi, hj]

omit [Fintype V] in
private theorem local_completion (S T : Finset V) (h : Disjoint S T) (i j : V) :
    let u := fun i => 1 - mark S i - mark T i
    let x := fun i => mark S i + u i / 2
    mark S i * mark T j + mark T i * mark S j + (u i + u j) / 4 ≤
      x i * (1 - x j) + (1 - x i) * x j := by
  dsimp
  rcases alternatives S T h i with ⟨hi, hi'⟩|⟨hi, hi'⟩|⟨hi, hi'⟩ <;>
    rcases alternatives S T h j with ⟨hj, hj'⟩|⟨hj, hj'⟩|⟨hj, hj'⟩ <;>
      norm_num [hi, hi', hj, hj']

/-- Complete omitted vertices by unbiased independent choices. See `lem:completion`. -/
theorem completion (V : Type) [Fintype V] (H : Kernel V)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0)
    (S T : Finset V) (hst : Disjoint S T) :
    ∃ X : Finset V, rectangle H S T + ((Fintype.card V : ℝ) - #S - #T) / 4 ≤
      rectangle H X Xᶜ := by
  let u := fun i => 1 - mark S i - mark T i
  let x := fun i => mark S i + u i / 2
  let y := fun i => 1 - x i
  let one := fun _ : V => (1 : ℝ)
  have hx : Box x := by
    intro i
    rcases alternatives S T hst i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      norm_num [x, u, a, b]
  have sum : form H (mark S) (mark T) + form H (mark T) (mark S) +
      (form H u one + form H one u) / 4 ≤ form H x y + form H y x := by
    unfold form
    simp only [← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hm := mul_le_mul_of_nonneg_left (local_completion S T hst i j) (hH.1 i j)
    change H i j * (mark S i * mark T j + mark T i * mark S j + (u i + u j) / 4) ≤
      H i j * (x i * y j + y i * x j) at hm
    unfold one
    linarith only [hm]
  rw [form_flip hH.2.1 (mark T), form_flip hH.2.1 one, form_flip hH.2.1 y, form_mark,
    form_one hH] at sum
  have hu : ∑ i, u i = (Fintype.card V : ℝ) - #S - #T := by
    simp [u, sum_sub_distrib, sum_mark]
  rw [hu] at sum
  obtain ⟨X, hX⟩ := roundCut V H hd x hx
  change form H x y ≤ _ at hX
  exact ⟨X, by linarith only [sum, hX]⟩

theorem rectangle_le {H : Kernel V} (hH : Stochastic H) (S T : Finset V) :
    rectangle H S T ≤ (#S : ℝ) := by
  calc
    _ ≤ ∑ i ∈ S, ∑ j, H i j :=
      sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun j _ _ => hH.1 i j)
    _ = _ := by simp [hH.2.2]

theorem rectangle_calibrated (H R : Kernel V) (μ : ℝ) (S T : Finset V) :
    rectangle (calibrated H R μ) S T = rectangle H S T +
      (#S : ℝ) * #T / Fintype.card V + μ * rectangle R S T := by
  simp only [rectangle, calibrated, sum_add_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul]
  ring

private theorem ordered_transfer (H R : Kernel V) (γ μ : ℝ)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0) (hR : Stochastic R)
    (hc : CutBound H γ) (hμ : Calibration μ) (S T : Finset V)
    (hst : Disjoint S T) (hle : #S ≤ #T) :
    rectangle (calibrated H R μ) S T ≤ (γ + 1 / 2 + μ) * scale S T := by
  by_cases hS : S = ∅
  · simp [hS, rectangle, scale]
  have hp : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (card_pos.mpr (ne_empty_iff_nonempty.mp hS)) (card_le_univ S)
  have hn : (#S : ℝ) + #T ≤ Fintype.card V := by
    have hu := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint hst] at hu
    exact_mod_cast hu
  obtain ⟨X, hX⟩ := completion V H hH hd S T hst
  have hu := calibration #S #T (rectangle H S T) (Fintype.card V) μ
    (Nat.cast_nonneg _) (by exact_mod_cast hle) hn (rectangle_le hH S T) hμ
  have hcut : 2 * rectangle H S T + ((Fintype.card V : ℝ) - #S - #T) / 2 ≤
      γ * Fintype.card V := by linarith only [hc X, hX]
  have hscale : 0 ≤ scale S T := Real.sqrt_nonneg _
  have hc' := mul_le_mul_of_nonneg_right hcut hscale
  have hm := mul_le_mul_of_nonneg_left (rectangle_le hR S T) (mul_nonneg hp.le hμ.1)
  rw [rectangle_calibrated]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_add, mul_div_cancel₀ _ hp.ne']
  unfold scale at *
  linarith only [hu, hc', hm]

/-- A cut upper bound controls all disjoint rectangles. See `thm:transfer`. -/
theorem transfer (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0) (hR : Stochastic R)
    (hc : CutBound H γ) (hμ : Calibration μ) :
    UpperWeight (calibrated H R μ) (γ + 1 / 2 + μ) := by
  intro S T hst
  rcases le_total (#S) (#T) with hle|hle
  · exact ordered_transfer H R γ μ hH hd hR hc hμ S T hst hle
  · have hsym : ∀ i j, calibrated H R μ i j = calibrated H R μ j i := by
      intro i j
      unfold calibrated
      rw [hH.2.1 i j, hR.2.1 i j]
    rw [rectangle_flip hsym, show scale S T = scale T S by simp [scale, mul_comm]]
    exact ordered_transfer H R γ μ hH hd hR hc hμ T S hst.symm hle

/-- A bisecting cut that crosses the entire auxiliary kernel attains the bound.
See `lem:attainment`. -/
theorem attainment (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (S : Finset V) (hS : 2 * #S = Fintype.card V)
    (hH : 2 * rectangle H S Sᶜ = γ * Fintype.card V) (hR : rectangle R S Sᶜ = #S) :
    rectangle (calibrated H R μ) S Sᶜ = (γ + 1 / 2 + μ) * scale S Sᶜ := by
  have he : #Sᶜ = #S := by rw [card_compl]; omega
  have hs : scale S Sᶜ = (#S : ℝ) := by
    rw [scale, he, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hn : (Fintype.card V : ℝ) = 2 * #S := by exact_mod_cast hS.symm
  rw [rectangle_calibrated, hR, he, hs, hn]
  rw [hn] at hH
  have hh : (#S : ℝ) * #S / (2 * #S) = #S / (2:ℝ) := by
    by_cases hz : (#S : ℝ) = 0
    · simp [hz]
    · field_simp
  linarith only [hh, hH]

end DisjointDensity
