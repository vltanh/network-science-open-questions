module

public import ShuffleCriterion.Energy
public import ShuffleCriterion.Contract

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

namespace ShuffleCriterion

variable {G : Type} [Group G] [Fintype G]

private def reachable (A : Set G) (t : ℕ) : Finset G :=
  univ.filter fun x => Word A x t t

private lemma walk_mass (P : Law G) (t : ℕ) : ∑ x, walk P t x = 1 := by
  unfold walk
  rw [mass_run]
  simp

private lemma walk_pos (P : Law G) (t : ℕ) (x : G) : 0 ≤ walk P t x := by
  induction t generalizing x with
  | zero => simp [walk, run]; split <;> norm_num
  | succ t ih =>
    exact sum_nonneg fun g _ => mul_nonneg (P.pos g) (ih (x * g⁻¹))

private lemma retain (P : Law G) (A : Set G) (t : ℕ) (g : G) :
    (∑ x ∈ reachable A t, walk P t x) * P.p g - (if g ∈ A then 0 else P.p g) ≤
      P.p g * ∑ x ∈ reachable A (t + 1), walk P t (x * g⁻¹) := by
  by_cases hg : g ∈ A
  · have hi : (reachable A t).image (fun x => x * g) ⊆ reachable A (t + 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact ((mem_filter.mp hx).2).mul (.letter _ hg)
    rw [ite_eq_left hg, sub_zero, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (P.pos g)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hi
      (fun x _ _ => walk_pos P t (x * g⁻¹)))
    rw [sum_image (fun _ _ _ _ h => mul_right_cancel h)]
    simp
  · have h1 : ∑ x ∈ reachable A t, walk P t x ≤ 1 :=
      (sum_le_univ_sum_of_nonneg (walk_pos P t)).trans_eq (walk_mass P t)
    rw [ite_eq_right hg]
    exact (sub_nonpos.mpr (mul_le_of_le_one_left (P.pos g) h1)).trans
      (mul_nonneg (P.pos _) (sum_nonneg fun _ _ => walk_pos _ _ _))

private lemma many (P : Law G) (A : Set G) (t : ℕ) :
    1 - (t : ℝ) * (∑ g, if g ∈ A then (0 : ℝ) else P.p g) ≤
      ∑ x ∈ reachable A t, walk P t x := by
  induction t with
  | zero =>
    have h : (1 : G) ∈ reachable A 0 := mem_filter.mpr ⟨mem_univ _, by simpa using
      (Word.empty (A := A))⟩
    simp [walk, run, h]
  | succ t ih =>
    have hb := sum_le_sum (s := univ) fun g _ => retain P A t g
    rw [sum_sub_distrib, ← mul_sum, P.total, mul_one] at hb
    simp only [mul_sum] at hb
    rw [sum_comm] at hb
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact (sub_le_sub_right ih _).trans hb

private lemma half (P : Law G) (t : ℕ) (Y : Finset G) (ht : tv (walk P t) ≤ 1 / 4)
    (hm : 3 / 4 < ∑ x ∈ Y, walk P t x) :
    Fintype.card G < 2 * Y.card := by
  let u := (Fintype.card G : ℝ)⁻¹
  have hu : ∑ _ : G, u = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (order_pos G).ne'
  have hs : (∑ x ∈ Y, walk P t x) - Y.card * u =
      ∑ x, if x ∈ Y then walk P t x - u else 0 := by
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp
  have h1 : 2 * ∑ x, (if x ∈ Y then walk P t x - u else 0) ≤
      (∑ x, (walk P t x - u)) + ∑ x, |walk P t x - u| := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · linarith [le_abs_self (walk P t x - u)]
    · linarith [neg_le_abs (walk P t x - u)]
  rw [← hs, sum_sub_distrib, walk_mass, hu] at h1
  change (∑ x, |walk P t x - u|) / 2 ≤ 1 / 4 at ht
  have h2 : (1 : ℝ) < 2 * Y.card * u := by linarith
  unfold u at h2
  rw [← div_eq_mul_inv, lt_div_iff₀ (order_pos G), one_mul] at h2
  exact_mod_cast h2

/-- Rapid convergence forces short balanced expressions in each large family of moves. See `thm:necessary`. -/
theorem necessary {G : Type} [Group G] [Fintype G] (P : Law G) (t : ℕ)
    (ht : 0 < t) (hm : tv (walk P t) ≤ 1 / 4) :
    Robust P (1 / (4 * (t : ℝ))) (2 * t) := by
  intro A hA g
  let Y := reachable A t
  have ht' : 0 < (t : ℝ) := by positivity
  have hm' : 3 / 4 < ∑ x ∈ Y, walk P t x := by
    refine lt_of_lt_of_le ?_ (many P A t)
    have he : (t : ℝ) * (1 / (4 * t)) = 1 / 4 := by field_simp
    linarith [mul_lt_mul_of_pos_left (show _ < _ from hA) ht']
  have hy := half P t Y hm hm'
  have hi : ¬Disjoint Y (Y.image (fun x => g * x)) := by
    intro hi
    have h := (Y ∪ Y.image (fun x => g * x)).card_le_univ
    rw [card_union_of_disjoint hi, card_image_of_injective _
      (fun _ _ h => mul_left_cancel h)] at h
    omega
  obtain ⟨y, hy, him⟩ := not_disjoint_iff.mp hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp him
  have hy' : Word A (g * x) t t := (mem_filter.mp hy).2
  have hx' : Word A x t t := (mem_filter.mp hx).2
  exact ⟨t + t, by omega, by simpa using hy'.mul hx'.inv⟩

end ShuffleCriterion
