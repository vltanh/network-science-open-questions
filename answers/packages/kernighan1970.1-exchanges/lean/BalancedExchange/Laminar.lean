module

public import BalancedExchange.Similarity
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} [DecidableEq V] [Fintype V] {h : V → V → ℝ}

omit [Fintype V] in
theorem combine (L M : Finset (Finset V)) (c d : Finset V → ℝ) (x y : V) :
    (∑ S ∈ L ∪ M, if x ∈ S ∧ y ∈ S then
      (if S ∈ L then c S else 0) + (if S ∈ M then d S else 0) else 0) =
    (∑ S ∈ L, if x ∈ S ∧ y ∈ S then c S else 0) +
    ∑ S ∈ M, if x ∈ S ∧ y ∈ S then d S else 0 := by
  have extend (S : Finset (Finset V)) (t : Finset V → ℝ) (sub : S ⊆ L ∪ M) :
      (∑ A ∈ L ∪ M, if A ∈ S then t A else 0) = ∑ A ∈ S, t A := by
    rw [← sum_filter, show (L ∪ M).filter (· ∈ S) = S by ext; grind]
  rw [← extend L (fun S => if x ∈ S ∧ y ∈ S then c S else 0) subset_union_left,
    ← extend M (fun S => if x ∈ S ∧ y ∈ S then d S else 0) subset_union_right,
    ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp_all

noncomputable def positivePairs (h : V → V → ℝ) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ 0 < h p.1 p.2

theorem in_positive {x y : V} :
    (x,y) ∈ positivePairs h ↔ x ≠ y ∧ 0 < h x y := by
  simp [positivePairs]

/-- Subtracting successive positive levels of an ultrametric similarity
    gives nonnegative weights on a hierarchy. See `lem:levels`. -/
theorem levels (s : Similar h) :
    ∃ (L : Finset (Finset V)) (c : Finset V → ℝ), Hierarchy L ∧
      (∀ S ∈ L, 0 ≤ c S ∧ Close h S) ∧
      ∀ x y, x ≠ y → h x y = ∑ S ∈ L, if x ∈ S ∧ y ∈ S then c S else 0 := by
  generalize he : positivePairs h = P
  induction P using Finset.strongInductionOn generalizing h with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · obtain ⟨⟨u,v⟩, huv, least⟩ := P.exists_min_image (fun p => h p.1 p.2) ne
      have pos : 0 < h u v := (in_positive.mp (he.symm ▸ huv)).2
      let f := fun x y => max (h x y - h u v) 0
      have strict : positivePairs f ⊂ P := by
        rw [← he]
        constructor
        · rintro ⟨x,y⟩ hp
          obtain ⟨neq, hp⟩ := in_positive.mp hp
          exact in_positive.mpr ⟨neq, by
            unfold f at hp
            rcases lt_max_iff.mp hp with l | l <;> linarith⟩
        · intro all
          have fail := (in_positive.mp (all (he.symm ▸ huv))).2
          simp [f] at fail
      obtain ⟨L,c,lam,ok,eq⟩ := ih _ strict (s.lower (h u v)) rfl
      have close {S} (hs : S ∈ L) : Close h S := by
        intro a ha b hb nab
        have hp := (ok S hs).2 a ha b hb nab
        rcases lt_max_iff.mp hp with l | l <;> linarith
      refine ⟨classes h ∪ L, fun S =>
        (if S ∈ classes h then h u v else 0) + (if S ∈ L then c S else 0), ?_, ?_, ?_⟩
      · intro S hs T ht
        rcases mem_union.mp hs with a | a <;> rcases mem_union.mp ht with b | b
        · exact Or.inr (inside_class s a (class_close s b))
        · exact Or.inr (inside_class s a (close b))
        · rcases inside_class s b (close a) with lr | dis
          · exact Or.inl lr
          · exact Or.inr (Or.inr dis.symm)
        · exact lam S a T b
      · intro S hs
        constructor
        · exact add_nonneg (by split <;> linarith) (by
            split
            next mem => exact (ok _ mem).1
            next => exact le_rfl)
        · exact (mem_union.mp hs).elim (class_close s) close
      · intro x y nxy
        rw [combine (classes h) L (fun _ => h u v) c, class_penalty s x y nxy, ← eq x y nxy]
        by_cases p : 0 < h x y
        · have le : h u v ≤ h x y := least (x,y) (he ▸ in_positive.mpr ⟨nxy, p⟩)
          rw [ite_eq_left p, max_eq_left (sub_nonneg.mpr le)]
          ring
        · have z := le_antisymm (le_of_not_gt p) (s.pos x y nxy)
          rw [ite_eq_right p, z, max_eq_right (by linarith : (0:ℝ) - h u v ≤ 0), zero_add]
    · refine ⟨∅, fun _ => 0, by simp [Hierarchy], by simp, fun x y nxy => ?_⟩
      rw [sum_empty]
      exact le_antisymm (le_of_not_gt fun xy =>
        ne ⟨(x,y), he ▸ in_positive.mpr ⟨nxy,xy⟩⟩) (s.pos x y nxy)

end BalancedExchange
