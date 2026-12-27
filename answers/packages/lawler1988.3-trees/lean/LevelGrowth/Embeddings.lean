module

public import LevelGrowth.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

private theorem trimLast (T : WordTree α) (w : List α) (a : α)
    (hw : T.vertex (w ++ [a])) : T.vertex w := by
  apply T.trim _ a
  simpa only [WordTree.vertex, List.length_append, List.length_singleton] using hw

private theorem trimSuffix (T : WordTree α) (v u : List α)
    (hv : T.vertex (v ++ u)) : T.vertex v := by
  induction u using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton u a ih =>
    rw [← List.append_assoc] at hv
    exact ih (trimLast T _ a hv)

/-- Deleting the fixed suffix embeds the labelled descendant tree. See `lem:embedding`. -/
theorem subCayley (T : WordTree α) : T.SubCayley := by
  intro u _
  let f (x : List α) := x.take (x.length - u.length)
  have remove (x : List α) : f (x ++ u) = x := by
    simp only [f, List.length_append, Nat.add_sub_cancel, List.take_left]
  refine ⟨f, by simp [f], ?_, ?_, ?_⟩
  · rintro _ ⟨_, x, rfl⟩ _ ⟨_, y, rfl⟩ h
    rw [remove, remove] at h
    rw [h]
  · rintro _ ⟨hv, x, rfl⟩
    change T.vertex (f (x ++ u))
    rw [remove]
    exact trimSuffix T x u hv
  · rintro _ ⟨_, x, rfl⟩ _ ⟨_, y, rfl⟩ a
    rw [remove, remove]
    change y = a :: x ↔ y ++ u = (a :: x) ++ u
    exact ⟨fun h => congrArg (· ++ u) h, List.append_cancel_right⟩

end LevelGrowth
