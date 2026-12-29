module

public import LateClique.NumericClasses

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace LateClique.Cubic

lemma deletion {α : Type} [DecidableEq α] (S : Finset α) (f g : Finset α → ℝ) :
    ∑ U ∈ S.powerset, f U * ∑ p ∈ U, g (U.erase p) =
      ∑ U ∈ S.powerset, ∑ p ∈ S \ U, f (insert p U) * g U := by
  simp only [mul_sum]
  rw [← sum_sigma S.powerset (fun v => v) (fun v => f v.1 * g (v.1.erase v.2)),
      ← sum_sigma S.powerset (fun v => S \ v) (fun v => f (insert v.2 v.1) * g v.1)]
  refine sum_bij' (fun v _ => ⟨v.1.erase v.2,v.2⟩) (fun v _ => ⟨insert v.2 v.1,v.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hU,hp⟩ := mem_sigma.mp hv
    have hu := mem_powerset.mp hU
    exact mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hu),
      Finset.mem_sdiff.mpr ⟨hu hp, notMem_erase _ _⟩⟩
  · intro v hv
    obtain ⟨hU,hp⟩ := mem_sigma.mp hv
    exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset (Finset.mem_sdiff.mp hp).1
      (mem_powerset.mp hU)),mem_insert_self _ _⟩
  · intro v hv
    simp [insert_erase (mem_sigma.mp hv).2]
  · intro v hv
    simp [erase_insert (Finset.mem_sdiff.mp (mem_sigma.mp hv).2).2]
  · intro v hv
    simp [insert_erase (mem_sigma.mp hv).2]

/-- Exchange deletion and insertion in a sum over the Boolean lattice. -/
lemma transpose (f : Row ℝ) (g : EdgeSet 4 → ℝ) :
    ∑ U ∈ E.powerset, f.weight U * ∑ p ∈ U, g (U.erase p) =
      ∑ U ∈ E.powerset, f.parents.weight U * g U := by
  have h (U : EdgeSet 4) (hu : U ∈ E.powerset) :
      f.parents.weight U * g U = ∑ p ∈ E \ U, f.weight (insert p U) * g U := by
    rw [← parent_sum (mem_powerset.mp hu), sum_mul]
  rw [sum_congr rfl h]
  exact deletion E f.weight g

def total (f : Row ℝ) : ℝ :=
  f.zero + 6*f.single + 12*f.wedge + 3*f.matching + 4*f.triangle +
    16*f.spanning + 15*f.four + 6*f.five + f.full

/-- Sum the initial weights by eliminating the nonempty states in decreasing order of size. -/
lemma initial_sum (f : Row ℝ) : ∑ U ∈ E.powerset, f.weight U = total f := by
  let u := f.full / 6
  let t := (f.five+u) / 5
  let r := (f.four+2*t) / 4
  let g := (f.spanning+3*r) / 3
  let h := (f.triangle+3*r) / 3
  let m := (f.matching+4*g) / 2
  let w := (f.wedge+3*g+h) / 2
  let e := f.single+4*w+m
  let q : Row ℝ := ⟨0,e,w,m,h,g,r,t,u⟩
  have hcalc (U : EdgeSet 4) (hU : U ∈ E.powerset) :
      f.weight U = q.weight U * #U - q.parents.weight U +
        (if U = ∅ then total f else 0) := by
    simp only [← card_eq_zero]
    unfold Row.weight
    have hs := shape (mem_powerset.mp hU)
    generalize #U = k at hs ⊢
    generalize #(support U) = a at hs ⊢
    cases hs <;> norm_num [Row.get, Row.parents, q, e, w, m, h, g, r, t, u, total]
    ring
  have ht := transpose q (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at ht
  rw [sum_congr rfl hcalc, sum_add_distrib, sum_sub_distrib, ht, sub_self, zero_add]
  simp

/-- The flag selects upper or lower comparisons. -/
def bound (up : Bool) (x y : ℝ) := if up then y ≤ x else x ≤ y

variable {up : Bool} {x y z : ℝ}

lemma bound.trans (h : bound up x y) (g : bound up y z) : bound up x z := by
  cases up
  · exact le_trans (show x ≤ y from h) g
  · exact le_trans (show z ≤ y from g) h

lemma bound.mul (h : bound up x y) (hz : 0 ≤ z) : bound up (x*z) (y*z) := by
  cases up
  · exact mul_le_mul_of_nonneg_right (show x ≤ y from h) hz
  · exact mul_le_mul_of_nonneg_right (show y ≤ x from h) hz

lemma bound.cancel (hz : 0 < z) (h : bound up (z*x) (z*y)) : bound up x y := by
  cases up
  · exact (mul_le_mul_iff_right₀ hz).mp (show z*x ≤ z*y from h)
  · exact (mul_le_mul_iff_right₀ hz).mp (show z*y ≤ z*x from h)

lemma bound.cancel_add (h : bound up (x+z) (y+z)) : bound up x y := by
  cases up
  · exact (add_le_add_iff_right z).mp (show x+z ≤ y+z from h)
  · exact (add_le_add_iff_right z).mp (show y+z ≤ x+z from h)

lemma bound.sum {f g : EdgeSet 4 → ℝ} (h : ∀ U ∈ E.powerset, bound up (f U) (g U)) :
    bound up (∑ U ∈ E.powerset, f U) (∑ U ∈ E.powerset, g U) := by
  cases up
  · exact sum_le_sum (show ∀ U ∈ E.powerset, f U ≤ g U from h)
  · exact sum_le_sum (show ∀ U ∈ E.powerset, g U ≤ f U from h)

def D (j e a : ℕ) : ℝ := outsidePairs j + 2*(a:ℝ)*j + e

/-- Pair class weights with the scaled tail probabilities over all missing sets. -/
def value (j : ℕ) (f : Row ℝ) : ℝ :=
  rising 0 j 4 * ∑ U ∈ E.powerset, f.weight U * tailProb E U j

lemma initial (f : Row ℝ) : value 0 f = 24 * total f := by
  have h (U : EdgeSet 4) (hU : U ∈ E.powerset) :
      f.weight U * tailProb E U 0 = f.weight U := by
    rw [start_full (mem_powerset.mp hU), mul_one]
  rw [value, sum_congr rfl h, initial_sum, rising_start]
  norm_num [Nat.factorial]

lemma pair_D (j : ℕ) {U : EdgeSet 4} (hu : U ⊆ E) :
    pairCount E U j = D j #U #(support U) := by
  rw [pairCount,inside_full _ hu,D]
  push_cast
  rfl

lemma top_D (j : ℕ) : pairCount E E j = D j 6 4 := by
  rw [pair_D j (Subset.refl _), card_E, target.all_active (by decide)]
  simp

/-- Classwise inequalities for the adjoint recurrence. -/
def transition (up : Bool) (j : ℕ) (f g : Row ℝ) : Prop :=
  ∀ e a, Shape e a → bound up (D j e a * f.get e a)
    (D j 6 4 * g.get e a + f.parents.get e a)

lemma dual_step {j : ℕ} (hj : 1 ≤ j) {f g : Row ℝ} (ht : transition up j f g) :
    bound up (value (j-1) f) (value j g) := by
  have hD : 0 < D j 6 4 := top_D j ▸ pair_pos hj E E
  have hr := rising_top (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) target hj
  rw [top_D] at hr
  have ha : bound up
      (∑ U ∈ E.powerset, pairCount E U j * f.weight U * tailProb E U j)
      (∑ U ∈ E.powerset, (D j 6 4 * g.weight U + f.parents.weight U) * tailProb E U j) := by
    apply bound.sum
    intro U hU
    have hu := mem_powerset.mp hU
    rw [pair_D j hu]
    exact (ht _ _ (shape hu)).mul (tail_pos target hu j).le
  have he (U : EdgeSet 4) :
      pairCount E U j * f.weight U * tailProb E U j =
        outsidePairs j * (f.weight U * tailProb E U (j-1)) +
        f.weight U * ∑ p ∈ U, tailProb E (U.erase p) j := by
    have h := pair_pos hj E U
    rw [step_tail _ _ hj]
    field_simp
  simp_rw [he, add_mul] at ha
  rw [sum_add_distrib, ← mul_sum, transpose f (fun U => tailProb E U j),
    sum_add_distrib] at ha
  simp only [mul_assoc (D j 6 4), ← mul_sum] at ha
  have h := (bound.cancel_add ha).mul (rising_pos 0 j 4).le
  rw [mul_right_comm, show outsidePairs j * rising 0 j 4 =
      D j 6 4 * rising 0 (j-1) 4 by rw [mul_comm,hr,mul_comm],
    mul_right_comm (D j 6 4) _ (rising 0 j 4), mul_assoc, mul_assoc] at h
  exact bound.cancel hD h

end LateClique.Cubic
