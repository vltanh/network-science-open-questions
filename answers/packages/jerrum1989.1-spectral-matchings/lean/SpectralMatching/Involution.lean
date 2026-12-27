module

public import SpectralMatching.Bridge
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Involutions leaving precisely the vertices in F unmatched. -/
noncomputable def matchings (F : Finset V) : Finset (V → V) := by
  classical
  exact univ.filter (fun σ => Function.Involutive σ ∧ ∀ v, σ v = v ↔ v ∈ F)

/-- Each transposed pair contributes the edge weight once. -/
noncomputable def matchingWeight (P : V → V → ℝ) (σ : V → V) : ℝ :=
  ∏ v, if Fintype.equivFin V v < Fintype.equivFin V (σ v) then P v (σ v) else 1

/-- Perfect matching sum after deleting F. -/
noncomputable def partition (P : V → V → ℝ) (F : Finset V) : ℝ :=
  ∑ σ ∈ matchings F, matchingWeight P σ

variable {F : Finset V} {σ : V → V} {x y : V} {P : V → V → ℝ}

theorem mem_matchings : σ ∈ matchings F ↔
    Function.Involutive σ ∧ ∀ v, σ v = v ↔ v ∈ F := by
  classical
  simp [matchings]

omit [DecidableEq V] in
theorem matchingWeight_nonneg (hp : ∀ a b, 0 ≤ P a b) (τ : V → V) :
    0 ≤ matchingWeight P τ := by
  apply prod_nonneg
  intro v _
  split
  · apply hp
  · exact zero_le_one

theorem partition_nonneg (hp : ∀ a b, 0 ≤ P a b) (G : Finset V) :
    0 ≤ partition P G :=
  sum_nonneg fun _ _ => matchingWeight_nonneg hp _

namespace Switching

/-- Precompose with the transposition of x and y. -/
def toggle (x y : V) (σ : V → V) : V → V :=
  fun v => if v = x then σ y else if v = y then σ x else σ v

omit [Fintype V] in
theorem toggle_left : toggle x y σ x = σ y := by
  simp [toggle]

omit [Fintype V] in
theorem toggle_right (hxy : y ≠ x) : toggle x y σ y = σ x := by
  simp [toggle, hxy]

omit [Fintype V] in
theorem toggle_other {v : V} (hx : v ≠ x) (hy : v ≠ y) :
    toggle x y σ v = σ v := by
  simp [toggle, hx, hy]

omit [Fintype V] in
theorem toggle_twice (hxy : y ≠ x) : toggle x y (toggle x y σ) = σ := by
  funext v
  by_cases hx : v = x
  · rw [hx, toggle_left, toggle_right hxy]
  by_cases hy : v = y
  · rw [hy, toggle_right hxy, toggle_left]
  rw [toggle_other hx hy, toggle_other hx hy]

theorem partner (hs : σ ∈ matchings F) (hx : x ∉ F) : σ x ∉ insert x F := by
  obtain ⟨hi, hf⟩ := mem_matchings.mp hs
  intro hm
  rcases mem_insert.mp hm with he|he
  · exact hx ((hf x).mp he)
  · exact hx ((hf x).mp (hi.injective ((hf (σ x)).mpr he)))

theorem remove_pair (hs : σ ∈ matchings F) (hxy : y ≠ x) (h : σ x = y) :
    toggle x y σ ∈ matchings (insert y (insert x F)) := by
  obtain ⟨hi, hf⟩ := mem_matchings.mp hs
  have hyx : σ y = x := h ▸ hi x
  refine mem_matchings.mpr ⟨?_, ?_⟩
  · intro v
    by_cases hx : v = x
    · rw [hx, toggle_left, hyx, toggle_left, hyx]
    by_cases hy : v = y
    · rw [hy, toggle_right hxy, h, toggle_right hxy, h]
    have sx : σ v ≠ x := fun e => hy (hi.injective (e.trans hyx.symm))
    have sy : σ v ≠ y := fun e => hx (hi.injective (e.trans h.symm))
    rw [toggle_other hx hy, toggle_other sx sy, hi v]
  · intro v
    by_cases hx : v = x
    · simp [hx, toggle_left, hyx]
    by_cases hy : v = y
    · simp [hy, toggle_right hxy, h]
    simp [toggle_other hx hy, hf, hx, hy]

theorem add_pair (hs : σ ∈ matchings (insert y (insert x F))) (hx : x ∉ F)
    (hy : y ∉ insert x F) :
    toggle x y σ ∈ matchings F ∧ toggle x y σ x = y := by
  obtain ⟨hi, hf⟩ := mem_matchings.mp hs
  have hxy : y ≠ x := fun e => hy (mem_insert.mpr (.inl e))
  have hy' : y ∉ F := fun e => hy (mem_insert.mpr (.inr e))
  have sx : σ x = x := (hf x).mpr (by simp)
  have sy : σ y = y := (hf y).mpr (by simp)
  refine ⟨mem_matchings.mpr ⟨?_, ?_⟩, toggle_left.trans sy⟩
  · intro v
    by_cases ex : v = x
    · rw [ex, toggle_left, sy, toggle_right hxy, sx]
    by_cases ey : v = y
    · rw [ey, toggle_right hxy, sx, toggle_left, sy]
    have nx : σ v ≠ x := fun e => ex (hi.injective (e.trans sx.symm))
    have ny : σ v ≠ y := fun e => ey (hi.injective (e.trans sy.symm))
    rw [toggle_other ex ey, toggle_other nx ny, hi v]
  · intro v
    by_cases ex : v = x
    · simp [ex, toggle_left, sy, hxy, hx]
    by_cases ey : v = y
    · simp [ey, toggle_right hxy, sx, Ne.symm hxy, hy']
    simp [toggle_other ex ey, hf, ex, ey]

theorem weight_remove (sym : ∀ a b, P a b = P b a) (hi : Function.Involutive σ)
    (hxy : y ≠ x) (h : σ x = y) :
    matchingWeight P σ = P x y * matchingWeight P (toggle x y σ) := by
  let r := Fintype.equivFin V
  let f (τ : V → V) (v : V) := if r v < r (τ v) then P v (τ v) else 1
  let S := (univ.erase x).erase y
  have part (τ : V → V) : matchingWeight P τ = f τ x * f τ y * ∏ v ∈ S, f τ v := by
    rw [mul_assoc]
    unfold S
    rw [mul_prod_erase _ _ (mem_erase.mpr ⟨hxy, mem_univ y⟩),
      mul_prod_erase _ _ (mem_univ x)]
    rfl
  have agree : ∏ v ∈ S, f σ v = ∏ v ∈ S, f (toggle x y σ) v := by
    refine prod_congr rfl ?_
    intro v hv
    obtain ⟨hy, hx⟩ := mem_erase.mp hv
    simp only [f, toggle_other (mem_erase.mp hx).1 hy]
  have hyx : σ y = x := h ▸ hi x
  have pair : f σ x * f σ y = P x y := by
    rcases lt_or_gt_of_ne (show r x ≠ r y from r.injective.ne hxy.symm) with hlt|hgt
    · simp [f, h, hyx, hlt, not_lt_of_ge hlt.le]
    · simp [f, h, hyx, hgt, not_lt_of_ge hgt.le, sym y x]
  have unit : f (toggle x y σ) x * f (toggle x y σ) y = 1 := by
    simp [f, toggle_left, toggle_right hxy, h, hyx]
  rw [part σ, part (toggle x y σ), pair, unit, one_mul, agree]

theorem split_pair (sym : ∀ a b, P a b = P b a) (hx : x ∉ F) (hy : y ∉ insert x F)
    (g g' : (V → V) → ℝ)
    (hg : ∀ σ ∈ matchings F, σ x = y → g σ = g' (toggle x y σ)) :
    ∑ σ ∈ matchings F with σ x = y, matchingWeight P σ * g σ =
      P x y * ∑ τ ∈ matchings (insert y (insert x F)), matchingWeight P τ * g' τ := by
  have hxy : y ≠ x := fun e => hy (mem_insert.mpr (.inl e))
  rw [mul_sum]
  refine sum_bij' (fun σ _ => toggle x y σ) (fun τ _ => toggle x y τ)
      ?_ ?_ (fun _ _ => toggle_twice hxy) (fun _ _ => toggle_twice hxy) ?_
  · intro σ hσ
    obtain ⟨hs, h⟩ := mem_filter.mp hσ
    exact remove_pair hs hxy h
  · intro τ hτ
    exact mem_filter.mpr (add_pair hτ hx hy)
  · intro σ hσ
    obtain ⟨hs, h⟩ := mem_filter.mp hσ
    rw [weight_remove sym (mem_matchings.mp hs).1 hxy h, hg σ hs h, mul_assoc]

theorem partition_pair (sym : ∀ a b, P a b = P b a) (hx : x ∉ F) (hy : y ∉ insert x F) :
    ∑ σ ∈ matchings F with σ x = y, matchingWeight P σ =
      P x y * partition P (insert y (insert x F)) := by
  simpa only [partition, mul_one] using
    split_pair sym hx hy (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)

end Switching

end SpectralMatching
