module

public import HallTables.Newton

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HallTables


open scoped BigOperators

variable {q : ℕ}

private def cut (x y : Point q) (n : ℕ) : Prop :=
  ∀ j, if j.val < n then y j < x j else x j ≤ y j

private lemma splitCut (x y : Point q) (i : Fin q) (n : ℕ) (lo : i.val ≤ n) (hi : n ≤ i.val+1) :
    cut x y n ↔ aligned i univ x y ∧
      (if i.val < n then y i < x i else x i ≤ y i) := by
  have test : ∀ j : Fin q, j ≠ i → (j.val < n ↔ j < i) := by
    intro j ne
    omega
  constructor
  · intro h
    refine ⟨fun j ne => ?_, h i⟩
    simpa only [mem_univ,ite_true,halfLine,test j ne] using h j
  · rintro ⟨h,h'⟩ j
    by_cases he : j = i
    · subst j; exact h'
    simpa only [mem_univ,ite_true,halfLine,test j he] using h j he

/-- A telescoping sum of signed comparisons tests coordinatewise order. See `lem:pivot`. -/
theorem pivot {q : ℕ} [NeZero q] (x y : Point q) (deg : mass x ≤ mass y) :
    (∑ i : Fin q, if aligned i univ x y then (-1:ℚ)^i.val else 0) =
      if x ≤ y then 1 else 0 := by
  let B := fun k => if cut x y k then (-1:ℚ)^k else 0
  have diff : ∀ i : Fin q, (if aligned i univ x y then (-1:ℚ)^i.val else 0) =
      B i.val - B (i.val + 1) := by
    intro i
    dsimp only [B]
    simp only [splitCut x y i i.val (by omega) (by omega),
      splitCut x y i (i.val+1) (by omega) (by omega),lt_self_iff_false,ite_false,
      Nat.lt_succ_self,ite_true,pow_succ]
    by_cases h : aligned i univ x y
    · rcases le_or_gt (x i) (y i) with l|l
      · simp [h,l,l.not_gt]
      · simp [h,l,l.not_ge]
    · simp [h]
  have zero : cut x y 0 ↔ x ≤ y := by simp [cut,Pi.le_def]
  have last : ¬ cut x y q := by
    intro h
    have lt : mass y < mass x :=
      sum_lt_sum_of_nonempty univ_nonempty (fun j _ => by simpa [j.isLt] using h j)
    exact lt.not_ge deg
  rw [sum_congr rfl (fun i _ => diff i), Fin.sum_univ_eq_sum_range (fun t => B t - B (t+1)),
    sum_range_sub']
  simp [B,zero,last]

/-- At fixed degree the omitted coordinate is determined by the others. See `lem:inject`. -/
theorem inject {q : ℕ} (x y : Point q) (i : Fin q) (deg : mass x = mass y)
    (eq : ∀ j, j ≠ i → x j = y j) : x = y := by
  have h := sum_congr (s₁:=univ.erase i) (s₂:=univ.erase i) (f:=x) (g:=y) rfl
    (fun j hj => eq j (mem_erase.mp hj).1)
  unfold mass at deg
  rw [← sum_erase_add univ x (mem_univ i),← sum_erase_add univ y (mem_univ i),h] at deg
  funext j
  by_cases he : j = i
  · subst j; exact Nat.add_left_cancel deg
  exact eq j he

end HallTables
