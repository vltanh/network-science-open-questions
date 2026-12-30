module

public import ScoreLift.Blocks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreLift


open scoped BigOperators

private lemma colsBound {m l : ℕ} (X : Sheet m l) (j : Fin l) :
    (∑ i, (!X i j).toNat) + cols X j = m := by
  unfold cols
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, 1 := sum_congr rfl fun i _ => by cases X i j <;> rfl
    _ = _ := by simp

/-- The two kinds of players have explicit win totals. See `lem:totals`. -/
theorem totals {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hc : Tournament C) :
    (∀ i, wins (build R C X D) (.inl i) = wins R i + p * rows X i) ∧
    (∀ j a, wins (build R C X D) (.inr (j,a)) = half p + p * wins C j + (m - cols X j)) := by
  constructor
  · intro i
    unfold wins rows
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [build,mul_sum]
  intro j a
  have cut : ∀ k, (∑ b : Fin p, (build R C X D (.inr (j,a)) (.inr (k,b))).toNat) =
      (if k = j then half p else 0) + p * (C j k).toNat := by
    intro k
    by_cases h : j = k
    · subst k
      simp [build,hc.1,cycleDegree]
    · simp [build,h,Ne.symm h]
  unfold wins
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [cut,sum_add_distrib,← mul_sum]
  simp only [build]
  rw [sum_ite_eq',ite_eq_left (mem_univ j)]
  have eq := colsBound X j
  omega

private lemma digits {p a b x y : ℕ} (ha : a < p) (hb : b < p)
    (eq : a + p*x = b + p*y) : a = b ∧ x = y := by
  have q := congrArg (fun t => t % p) eq
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at q
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel eq)⟩

/-- The target scores force all margins and both outer tournaments. See `thm:scores`. -/
theorem scores {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hr : Tournament R) (hc : Tournament C)
    (r : Fin m → ℕ) (c : Fin l → ℕ) (hp : m < p) (bounds : ∀ j, c j ≤ m) :
    wins (build R C X D) = query p r c ↔
      R = orderWins m ∧ wins C = regular l ∧ rows X = r ∧ cols X = c := by
  obtain ⟨left,right⟩ := totals R C X D hc
  rw [← rowsForced R hr]
  constructor
  · intro h
    have row : ∀ i, wins R i = i.val ∧ rows X i = r i := by
      intro i
      have lim : wins R i ≤ m := by
        calc
          _ ≤ ∑ _ : Fin m, 1 := sum_le_sum fun y _ => by cases R i y <;> decide
          _ = m := by simp
      exact digits (lim.trans_lt hp) (i.isLt.trans hp)
        (by rw [← left,h];rfl)
    have col : ∀ j, wins C j = half l ∧ cols X j = c j := by
      intro j
      have eq := right j 0
      rw [h,query] at eq
      have d := digits (show m - cols X j < p by omega) (show m - c j < p by omega)
        (show m - cols X j + p * wins C j = m - c j + p * half l by omega)
      have lim := colsBound X j
      have bound := bounds j
      omega
    exact ⟨funext fun i => (row i).1,funext fun j => (col j).1,
      funext fun i => (row i).2,funext fun j => (col j).2⟩
  · rintro ⟨hR,hC,hX,hY⟩
    funext x
    rcases x with i | ⟨j,a⟩
    · rw [left,hR,hX];rfl
    · rw [right,hC,hY];rfl

end ScoreLift
