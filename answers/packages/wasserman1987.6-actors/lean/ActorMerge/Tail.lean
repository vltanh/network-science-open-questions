module

public import ActorMerge.Signs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ActorMerge

variable {V : Type}

/-- The upper-tail test controls the rejected weight on a finite set. See `lem:rank`. -/
theorem rank {X : Type} [Fintype X] (p : X → ℝ) (T : X → ℤ) (s : Finset X)
    {q : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : 0 ≤ q) :
    weight p (s.filter fun x => tail p T s x < q * weight p s) ≤ q * weight p s := by
  let A := s.filter fun x => tail p T s x < q * weight p s
  by_cases h : A.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_min_image A T h
    apply le_trans _ (mem_filter.mp hx).2.le
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, hm y hy⟩
    · exact fun y _ _ => hp y
  change weight p A ≤ _
  rw [not_nonempty_iff_eq_empty.mp h]
  simp only [weight,sum_empty]
  exact mul_nonneg hq (sum_nonneg fun x _ => hp x)

/-- Conditioning separately on each cell gives an unconditional bound. See `thm:conditioning`. -/
theorem conditional {I X : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (T : X → ℤ) (g : X → I) {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : 0 ≤ q) :
    weight p (fail p T g q) ≤ q * weight p univ := by
  unfold weight
  rw [← sum_fiberwise (fail p T g q) g p,← sum_fiberwise univ g p,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : (fail p T g q).filter (fun x => g x = i) =
      (cell g i).filter (fun x => tail p T (cell g i) x < q * weight p (cell g i)) := by
    ext x
    unfold fail cell
    repeat rw [mem_filter]
    by_cases hh : g x = i <;> simp [hh]
  rw [he]
  exact rank p T (cell g i) hp hq

/-- A union bound permits a different conditioning map for each test. See `thm:family`. -/
theorem simultaneous {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (p : X → ℝ) (T : J → X → ℤ) (g : J → X → I) {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (h : weight p univ = 1) (hq : 0 ≤ q) :
    weight p (univ.biUnion fun j => fail p (T j) (g j) q) ≤ Fintype.card J * q := by
  let A := fun j => fail p (T j) (g j) q
  let E := univ.biUnion A
  let w := fun j x => if x ∈ A j then p x else 0
  have hw (x : X) (j : J) : 0 ≤ w j x := by unfold w; split;exact hp x;exact le_rfl
  calc
    weight p E ≤ ∑ x, ∑ j, w j x := by
      change (∑ x ∈ E, p x) ≤ _
      apply le_trans (b:=∑ x ∈ E, ∑ j, w j x)
      · refine sum_le_sum fun x hx => ?_
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
        have hwj := single_le_sum (f:=fun j => w j x) (fun k _ => hw x k) hj
        have he : w j x = p x := ite_eq_left hxj
        rwa [he] at hwj
      exact sum_le_sum_of_subset_of_nonneg (subset_univ E) fun x _ _ =>
        sum_nonneg fun j _ => hw x j
    _ = ∑ j, weight p (A j) := by rw [sum_comm]; simp [weight,w]
    _ ≤ ∑ _j : J, q := by
      refine sum_le_sum fun j _ => ?_
      simpa [h] using conditional p (T j) (g j) hp hq
    _ = _ := by simp

end ActorMerge
