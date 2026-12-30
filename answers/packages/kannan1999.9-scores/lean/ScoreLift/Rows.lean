module

public import ScoreLift.Cycles

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreLift


open scoped BigOperators

private lemma winsOrder (m : ℕ) : wins (orderWins m) = Fin.val := by
  funext i
  have h : univ.filter (fun j => j < i) = Iio i := by ext; simp
  simp [wins,orderWins,Bool.toNat,h]

/-- Scores equal to the player indices determine the transitive tournament. See `lem:rows`. -/
theorem rowsForced {m : ℕ} (R : Arcs (Fin m)) (ok : Tournament R) :
    wins R = Fin.val ↔ R = orderWins m := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have lb : ∀ j ∈ univ, (orderWins m i j).toNat ≤ (R i j).toNat := by
        intro j _
        by_cases lt : j < i
        · rw [ok.2 j i lt.ne,ih j lt]
          simp [orderWins,lt,lt.not_gt]
        simp [orderWins,lt]
      have sum : wins (orderWins m) i = wins R i := by rw [h,winsOrder]
      funext j
      have eq := (sum_eq_sum_iff_of_le lb).mp sum j (mem_univ j)
      cases hij : R i j <;> cases hij' : orderWins m i j <;> simp_all only [Bool.toNat_false,
        Bool.toNat_true, Nat.zero_ne_one, Nat.one_ne_zero]
  · rintro rfl
    exact winsOrder m

end ScoreLift
