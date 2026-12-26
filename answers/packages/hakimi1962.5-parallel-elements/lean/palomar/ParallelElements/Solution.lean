module

public import ParallelElements.Descent

public section

open Finset ParallelElements

namespace ParallelElementsChallenge

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S : Finset V} {m t : ℕ}

omit [DecidableEq V] in
/-- Every edge contributes to exactly one of the two incidence counts. -/
theorem counts {g : Net V} (h : Realizes d S g) :
    singles S g + parallels S g = ∑ x ∈ S, d x := by
  exact ParallelElements.counts h

/-- A numerical test for at most t singleton edges. -/
theorem layers :
    FewSingles d S t ↔ ∃ (a b c : V → ℕ) (i j k : ℕ),
      Layer a S i ∧ Layer b S j ∧ Layer c S k ∧ k ≤ t ∧
      ∀ x ∈ S, d x = 2*a x + 3*b x + c x := by
  exact ParallelElements.layers

/-- Singleton bounds in terms of the forced leaf edges. -/
theorem singleton_bounds (h : Layer d S m) (pos : ∀ x ∈ S, 0 < d x) :
    FewSingles d S (floorCount d S m + 3) ∧
      ∀ t, FewSingles d S t → floorCount d S m ≤ t := by
  exact ParallelElements.singleton_bounds h pos

omit [DecidableEq V] in
/-- A linear cost on reserved pairs suffices for minimizing all parallel copies. -/
theorem minimum_test :
    FewParallels d S t ↔ ∃ (H : V → V → Bool) (g : Net V),
      Mask S H ∧ Rigid S H ∧ Realizes d S g ∧
      (∀ x ∈ S, ∀ y ∈ S, H x y = false → g x y ≤ 1) ∧
      mass S (fun x y ↦ if H x y then g x y else 0) ≤ 2*t := by
  exact ParallelElements.minimum_test

/-- Distinct positive degrees shifted by the complete graph attain the
threshold exactly for an additive partition into triples. -/
theorem matching {T : Finset ℕ} {q : ℕ} (pos : ∀ x ∈ T, 0 < x)
    (size : T.card = 3*q) (sum : (∑ x ∈ T, x) = 2*m) :
    FewParallels (fun x ↦ T.card - 1 + x) T (m+2*q) ↔ Paired T q := by
  exact ParallelElements.matching pos size sum

/-- Additional labels of degree equal to the complete graph degree preserve
the additive threshold. -/
theorem padded {T W : Finset ℕ} {q : ℕ} (sub : T ⊆ W) (pos : ∀ x ∈ T, 0 < x)
    (size : T.card = 3*q) (sum : (∑ x ∈ T, x) = 2*m) :
    FewParallels (fun x ↦ W.card - 1 + if x ∈ T then x else 0) W (m+2*q) ↔
      Paired T q := by
  exact ParallelElements.padded sub pos size sum

omit [DecidableEq V] in
/-- An interval test for the residual degrees after assigning single units. -/
theorem intervals {i j : ℕ} (sum : (∑ x ∈ S, d x) = 2*(2*i+3*j)) :
    (∃ a b, Layer a S i ∧ Layer b S j ∧ ∀ x ∈ S, d x = 2*a x + 3*b x) ↔
      (∀ x ∈ S, 3*(d x%2) ≤ d x ∧ d x%2 ≤ j ∧
        lower (d x) i ≤ upper (d x) j) ∧
      (∑ x ∈ S, (d x%2 + 2*lower (d x) i)) ≤ 2*j ∧
      2*j ≤ ∑ x ∈ S, (d x%2 + 2*upper (d x) j) := by
  exact ParallelElements.intervals sum

omit [DecidableEq V] in
/-- Above one, decreasing z succeeds whenever the empty and singleton
subsets still satisfy their lower constraints. -/
theorem descend {l u δ : V → ℕ} {r ε z : ℕ} (hz : 2 ≤ z) (e : ε ≤ 1)
    (small : ∀ x ∈ S, δ x ≤ 1) (budget : (∑ x ∈ S, δ x) ≤ 2*r)
    (zero : ε = 1 → (∑ x ∈ S, δ x) = 0)
    (w : Window S l u δ r ε z) (none : r ≤ ε + 2*(z-1))
    (one : ∀ x ∈ S, r ≤ ε + (z-1) + l x) :
    Window S l u δ r ε (z-1) := by
  exact ParallelElements.descend hz e small budget zero w none one

end ParallelElementsChallenge
