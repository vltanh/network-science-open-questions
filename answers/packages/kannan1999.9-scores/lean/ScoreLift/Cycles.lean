module

public import ScoreLift.Orbit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreLift


open scoped BigOperators

/-- A cyclic orientation has the same number of wins at every player. See `lem:degree`. -/
theorem cycleDegree {n : ℕ} [NeZero n] (D : Cyclic n) (a : Fin n) :
    (∑ b, (D.val (b-a)).toNat) = half n := by
  have pair : ∀ d, (D.val d).toNat + (D.val (-d)).toNat = if d = 0 then 0 else 1 := by
    intro d
    by_cases h : d = 0
    · simp [h,D.property.1]
    rw [D.property.2 d h,ite_eq_right h]
    cases D.val d <;> rfl
  have h : (∑ d, ((D.val d).toNat + (D.val (-d)).toNat)) + 1 = n := by
    simp_rw [pair]
    calc
      _ = ∑ d : Fin n, ((if d = 0 then 0 else 1) + if d = 0 then 1 else 0) := by
        rw [sum_add_distrib]
        simp
      _ = ∑ _d : Fin n, 1 := sum_congr rfl fun d _ => by split <;> simp
      _ = n := by simp
  have eq : (∑ d, (D.val (-d)).toNat) = ∑ d, (D.val d).toNat :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  rw [sum_add_distrib,eq] at h
  calc
    _ = ∑ d, (D.val d).toNat := Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl
    _ = half n := by unfold half; omega

private abbrev Reps (n : ℕ) [NeZero n] := {d : Fin n // d < -d}

private lemma noTie {n : ℕ} [NeZero n] (odd : Odd n) (d : Fin n) (h : d ≠ 0) : d ≠ -d := by
  intro eq
  have v := congrArg Fin.val eq
  rw [Fin.val_neg,ite_eq_right h] at v
  obtain ⟨k, hk⟩ := odd
  omega

private def extend {n : ℕ} [NeZero n] (odd : Odd n) (f : Reps n → Bool) : Cyclic n := by
  refine ⟨fun d => if x : d < -d then f ⟨d,x⟩ else
    if y : -d < -(-d) then !(f ⟨-d,y⟩) else false,?_,?_⟩
  · simp
  · intro d hd
    dsimp only
    rcases lt_or_gt_of_ne (noTie odd d hd) with h | h
    · have rev : ¬ -d < -(-d) := by simpa using h.le
      rw [dite_eq_right rev,dite_eq_left h]
      simp [h]
    · have rev : -d < -(-d) := by simpa using h
      rw [dite_eq_left rev,dite_eq_right h.not_gt,dite_eq_left rev]
      simp

/-- Cyclic orientations on an odd number of labelled players are counted by opposite pairs. See `lem:cycles`. -/
theorem cycleCount {n : ℕ} [NeZero n] (odd : Odd n) :
    Nat.card (Cyclic n) = 2^half n := by
  let take := fun (D : Cyclic n) (d : Reps n) => D.val d.val
  have bij : Function.Bijective take := by
    constructor
    · intro D E h
      apply Subtype.ext
      funext d
      by_cases hd : d = 0
      · simp [hd,D.property.1,E.property.1]
      rcases lt_or_gt_of_ne (noTie odd d hd) with r | r
      · exact congrFun h ⟨d,r⟩
      have eq : D.val (-d) = E.val (-d) := congrFun h ⟨-d, by simpa using r⟩
      simpa [D.property.2 d hd,E.property.2 d hd] using eq
    · intro f
      exact ⟨extend odd f,funext fun d => by simp [take,extend,d.property]⟩
  have count : Nat.card (Reps n) = half n := by
    have h := cycleDegree (extend odd fun _ => true) 0
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,← h]
    refine sum_congr rfl fun d _ => ?_
    simp only [sub_zero,extend]
    split <;> simp
  rw [Nat.card_congr (Equiv.ofBijective take bij),Nat.card_fun,count]
  simp [Nat.card_eq_fintype_card]

/-- Regular tournament counts at odd prime power orders reduce to cyclic counts. See `thm:regular`. -/
theorem regularCount {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (size : n = p^k) (odd : Odd n) :
    Nat.card (Fiber (regular n)) ≡ 2^half n [MOD p] := by
  let τ : Fin n → Fin n → Fin n := fun g x => x+g
  have ort := orbit (p:=p) ((Nat.card_fin n).trans size) (regular n) τ
    (fun x => add_zero x) (fun g h x => (add_assoc x g h).symm) (fun _ _ => rfl)
  let make (D : Cyclic n) : Fixed (regular n) τ := by
    refine ⟨⟨fun x y => D.val (y-x),⟨?_,?_⟩,funext (cycleDegree D)⟩,?_⟩
    · intro x
      simp [D.property.1]
    · intro x y h
      dsimp only
      rw [← neg_sub y x,D.property.2 _ (sub_ne_zero.mpr h.symm)]
    · intro g x y
      simp [τ]
  have bij : Function.Bijective make := by
    constructor
    · intro D E h
      apply Subtype.ext
      funext d
      simpa [make] using congrArg (fun F : Fixed (regular n) τ => F.val.val 0 d) h
    · intro F
      let A := F.val.val
      have diff : ∀ x y, A x y = A 0 (y-x) := by
        intro x y
        simpa [A,τ] using F.property x 0 (y-x)
      let D : Cyclic n := by
        refine ⟨A 0,F.val.property.1.1 0,?_⟩
        intro d hd
        have h : A d 0 = !(A 0 d) := F.val.property.1.2 0 d hd.symm
        rwa [diff d 0,zero_sub] at h
      exact ⟨D,Subtype.ext (Subtype.ext (funext fun x => funext fun y => (diff x y).symm))⟩
  rw [← Nat.card_congr (Equiv.ofBijective make bij),cycleCount odd] at ort
  exact ort

end ScoreLift
