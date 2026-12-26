module

public import SphereContributions.Palette

/-! A finite geometric-color bound for arbitrary conflict graphs. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {Y A : Type} [LinearOrder Y] [Fintype Y] [Fintype A] [DecidableEq A]

omit [Fintype Y] [Fintype A] [DecidableEq A] in
private def exchange (i : Y) : ((Y → A) × A) ≃ ((Y → A) × A) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv := by rintro ⟨c,a⟩; simp
  right_inv := by rintro ⟨c,a⟩; simp

omit [DecidableEq A] in
private theorem expose (w : A → ℝ) (hw : ∑ a, w a = 1) (i : Y) (F : (Y → A) → ℝ) :
    (∑ c, (∏ y, w (c y)) * F c) =
    ∑ c : Y → A, (∏ y, w (c y)) * ∑ a, w a * F (Function.update c i a) := by
  let f (z : (Y → A) × A) := (∏ y, w (z.1 y)) * F z.1 * w z.2
  have total : ∑ z, f z = ∑ c, (∏ y, w (c y)) * F c := by
    rw [Fintype.sum_prod_type]
    simp [f, ← mul_sum, hw]
  rw [← total, ← (exchange i).sum_comp f, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hr : ∏ y ∈ univ.erase i, w (Function.update c i a y) =
      ∏ y ∈ univ.erase i, w (c y) :=
    prod_congr rfl fun _ hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  change (∏ y, w (Function.update c i a y)) * F (Function.update c i a) * w (c i) = _
  rw [← prod_erase_mul _ _ (mem_univ i), hr, Function.update_self,
    ← prod_erase_mul _ (fun y => w (c y)) (mem_univ i)]
  ring

omit [Fintype Y] [Fintype A] in
private theorem last_test (D : Y → Finset Y) (hg : earlier D) (S : Finset Y)
    (i : Y) (hi : i ∈ S) (ht : ∀ j ∈ S, j ≤ i) (c : Y → A) (a : A) :
    proper D S (Function.update c i a) ↔ proper D (S.erase i) c ∧ a ∉ (D i).image c := by
  have hE (j : Y) (hj : j ∈ S) : (D j).image (Function.update c i a) = (D j).image c :=
    image_congr (fun k hk => Function.update_of_ne ((hg j k hk).trans_le (ht j hj)).ne _ _)
  constructor
  · intro hp
    refine ⟨fun j hj => ?_, ?_⟩
    · have h := hp j (mem_erase.mp hj).2
      rwa [hE _ (mem_erase.mp hj).2, Function.update_of_ne (mem_erase.mp hj).1] at h
    · have h := hp i hi
      rwa [hE i hi, Function.update_self] at h
  · rintro ⟨h0,h1⟩ j hj
    rw [hE j hj]
    by_cases he : j = i
    · rwa [he, Function.update_self]
    · rw [Function.update_of_ne he]
      exact h0 _ (mem_erase.mpr ⟨he,hj⟩)

/-- Probability of a proper coloring from a bound on every forbidden set. -/
theorem colour_lower (w : A → ℝ) (D : Y → Finset Y) (hg : earlier D)
    (S : Finset Y) {q : ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (ha : ∀ F : Finset A, #F ≤ Fintype.card Y →
      q^#F ≤ ∑ i, if i ∉ F then w i else 0) :
    q^(∑ i ∈ S, #(D i)) ≤ colourMass w D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · have h : (∑ c : Y → A, ∏ y, w (c y)) = 1 := by
        rw [← Fintype.prod_sum (κ := fun _ : Y => A) (fun _ => w)]
        simp [ht]
      simp [colourMass, proper, h]
    let i := S.max' hn
    have hi : i ∈ S := max'_mem _ _
    have hm : ∀ j ∈ S, j ≤ i := fun j hj => le_max' _ _ hj
    rw [← sum_erase_add _ _ hi, pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right
      (ih _ (erase_ssubset hi)) (pow_nonneg hq _)) ?_
    let F (c : Y → A) : ℝ := if proper D S c then 1 else 0
    change colourMass w D (S.erase i) * _ ≤ ∑ c : Y → A, (∏ y, w (c y)) * F c
    rw [expose w ht i F, colourMass, sum_mul]
    refine sum_le_sum fun c _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hw _)
    have hstep := last_test D hg S i hi hm c
    by_cases hc : proper D (S.erase i) c
    · have hcard : #((D i).image c) ≤ #(D i) := card_image_le
      have b := (pow_le_pow_of_le_one hq hQ hcard).trans
        (ha _ (hcard.trans (card_le_univ _)))
      simpa [F,hstep,hc] using b
    · simp [F,hstep,hc]

/-- A finite palette attaining the geometric lower bound with q per incompatible pair. -/
theorem geometric_colour (D : Y → Finset Y) (hg : earlier D) {q : ℝ} {m : ℕ}
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 1 ≤ (m:ℝ)*(1-q)) :
    q^(∑ i, #(D i)) ≤ colourMass (palette (Fintype.card Y) m q) D univ := by
  have hpos : 0 < m := by
    by_contra! he
    have h : m = 0 := by omega
    norm_num [h] at hm
  exact colour_lower _ _ hg _ hq hQ (palette_nonneg _ _ hq hQ)
    (palette_sum _ hpos _) (palette_avoid hq hQ hm)

end

end SphereContributions
