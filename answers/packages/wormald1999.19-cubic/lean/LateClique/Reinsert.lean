module

public import LateClique.Marked

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d t j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {I : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m} {g : Schedule k → EdgeHistory (Fin m) → ℝ}

inductive Unmixed : EdgeHistory (Fin k ⊕ Fin m) → Prop
  | nil : Unmixed []
  | left (x y : Fin k) {w} (h : Unmixed w) : Unmixed ({inl x,inl y} :: w)
  | right (v u : Fin m) {w} (h : Unmixed w) : Unmixed ({inr v,inr u} :: w)

lemma read_rank {z : EdgeHistory (Fin k ⊕ Fin m)} (hz : Unmixed z) :
    firstRank (readHistory z).1 ≤ (readHistory z).2.length := by
  induction hz with
  | nil => simp [readHistory,firstRank]
  | left => rw [read_left]; exact le_rfl
  | right _ _ _ ih =>
    rw [read_right]
    exact ih.trans (Nat.le_succ _)

lemma insert_outside (σ : Schedule k) (z : EdgeHistory (Fin m)) (v u : Fin m)
    (h : firstRank σ ≤ z.length) :
    insertSchedule σ ({v,u} :: z) = {inr v,inr u} :: insertSchedule σ z := by
  rcases σ with _|⟨⟨j,a⟩,σ⟩
  · simp [insertSchedule]
  change j ≤ z.length at h
  rw [insertSchedule,insertSchedule,List.length_cons,Nat.succ_sub h,
    List.take_succ_cons,List.drop_succ_cons,List.map_cons,List.cons_append]
  simp

lemma insert_read {z : EdgeHistory (Fin k ⊕ Fin m)} (hz : Unmixed z) :
    insertSchedule (readHistory z).1 (readHistory z).2 = z := by
  induction hz with
  | nil => simp [readHistory,insertSchedule]
  | left x y h ih => simp [read_left,stamp,insertSchedule,ih]
  | right v u h ih =>
    rw [read_right]
    dsimp only
    rw [insert_outside _ _ v u (read_rank h),ih]

lemma unmixed_test (d : ℕ) (E : EdgeSet k) (t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (f g : EdgeHistory (Fin k ⊕ Fin m) → ℝ) (h : ∀ z, Unmixed z → f z = g z) :
    history d t G (fun H z => indicator (realizes d E) H * f z) =
      history d t G (fun H z => indicator (realizes d E) H * g z) := by
  induction t generalizing G f g with
  | zero => rw [history,history,h _ .nil]
  | succ t ih =>
    have hz (x : Fin k) (v : Fin m) := mixed_zero E d t G x v
    rw [history,history]
    split
    · congr 1
      apply sum_congr rfl
      rintro ⟨(x|v),(y|u)⟩ _
      · apply ih
        intro z hu
        exact h _ (by convert! Unmixed.left x y hu using 1; congr!)
      · rw [history_zero_of_run_zero _ _ _ _ _ (hz x u),
          history_zero_of_run_zero _ _ _ _ _ (hz x u)]
      · rw [link_comm,history_zero_of_run_zero _ _ _ _ _ (hz y v),
          history_zero_of_run_zero _ _ _ _ _ (hz y v)]
      apply ih
      intro z hu
      exact h _ (by convert! Unmixed.right v u hu using 1; congr!)
    exact ih _ _ _ h

lemma marked_reinsert (d : ℕ) (E : EdgeSet k) (f : EdgeHistory (Fin k ⊕ Fin m) → ℝ) :
    markedMean d E (fun σ w => f (insertSchedule σ w)) =
      historyMean d (fun H z => indicator (realizes d E) H * f z) :=
  unmixed_test d E _ _ _ _ (fun _ hz => congrArg f (insert_read hz))

end LateClique
