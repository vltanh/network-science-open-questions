module

public import ScoreLift.Rows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreLift


open scoped BigOperators

/-- A table, two tournaments and cyclic internal games give an invariant tournament. See `lem:blocks`. -/
theorem blocks {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hr : Tournament R) (hc : Tournament C) :
    Tournament (build R C X D) ∧ stable (rotate m) (build R C X D) := by
  constructor
  · constructor
    · rintro (i|⟨j,a⟩)
      · exact hr.1 i
      simp [build,(D j).property.1]
    · rintro (i|⟨j,a⟩) (k|⟨u,b⟩) ne
      · exact hr.2 i k (fun h => ne (congrArg Sum.inl h))
      · rfl
      · simp [build]
      by_cases h : j = u
      · subst u
        have hn : b - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
        simp only [build,ite_true]
        rw [← neg_sub b a,(D j).property.2 _ hn]
      · simp [build,h,Ne.symm h,hc.2 j u h]
  · rintro g (i|⟨j,a⟩) (k|⟨u,b⟩)
    · rfl
    · rfl
    · rfl
    by_cases h : j = u
    · subst u
      simp [rotate,build]
    · simp [rotate,build,h]

/-- Every invariant tournament comes from these data. See `lem:shape`. -/
theorem shape {m l p : ℕ} [NeZero p] (F : Arcs (Players m l p)) (ok : Tournament F)
    (fix : stable (rotate m) F) :
    ∃ (R : Arcs (Fin m)) (C : Arcs (Fin l)) (X : Sheet m l) (D : Fin l → Cyclic p),
      Tournament R ∧ Tournament C ∧ F = build R C X D := by
  let R : Arcs (Fin m) := fun i k => F (.inl i) (.inl k)
  let C : Arcs (Fin l) := fun j u => F (.inr (j,0)) (.inr (u,0))
  let X : Sheet m l := fun i j => F (.inl i) (.inr (j,0))
  have left : ∀ i j a, F (.inl i) (.inr (j,a)) = X i j := by
    intro i j a
    simpa [X,rotate] using fix (fun _ => a) (.inl i) (.inr (j,0))
  have within : ∀ j a b, F (.inr (j,a)) (.inr (j,b)) = F (.inr (j,0)) (.inr (j,b-a)) := by
    intro j a b
    simpa [rotate] using fix (fun _ => a) (.inr (j,0)) (.inr (j,b-a))
  let D (j : Fin l) : Cyclic p := by
    refine ⟨fun d => F (.inr (j,0)) (.inr (j,d)),ok.1 _,?_⟩
    intro d hd
    have rev := ok.2 (.inr (j,0)) (.inr (j,d)) (by simp [hd.symm])
    rwa [within j d 0,zero_sub] at rev
  refine ⟨R,C,X,D,⟨fun i => ok.1 _,fun i k ne => ok.2 _ _ (by simp [ne])⟩,
    ⟨fun j => ok.1 _,fun j u ne => ok.2 _ _ (by simp [ne])⟩,?_⟩
  funext x y
  rcases x with i | ⟨j,a⟩ <;> rcases y with k | ⟨u,b⟩
  · rfl
  · exact left i u b
  · rw [ok.2 (.inl k) (.inr (j,a)) (by simp),left]
    rfl
  · by_cases h : j = u
    · subst u
      simpa [build,D] using within j a b
    · simpa [rotate,build,C,h,Ne.symm h] using
        fix (fun t => if t = j then a else b) (.inr (j,0)) (.inr (u,0))

end ScoreLift
