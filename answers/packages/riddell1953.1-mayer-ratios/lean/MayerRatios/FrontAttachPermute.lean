module

public import MayerRatios.FrontDefs
public import MayerRatios.RootSymmetry
public import MayerRatios.TestLabels

@[expose] public section

namespace MayerRatios.Front

open Finset
open scoped Classical
noncomputable section

private lemma Attachment.off_root {ι : Type} {i j : ι} (h : i ≠ j) :
    Equiv.swap none (some j) (some i) = some i :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)

/-- The connected kernel is invariant under permutation of the free sites. -/
theorem permuteK {d n : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (x : Space d) (Y : Fin n → Space d) (e : Equiv.Perm (Fin n)) :
    pinnedK f x (Y ∘ e) = pinnedK f x Y := by
  have h := Test.kernel_equiv e (fun j => Y (e j) - x) (fun j => Y j - x)
    (fun _ => rfl) hf (fun _ => 1)
  rw [Test.constant,Test.constant,Fintype.card_fin] at h
  exact h.symm

/-- The distinguished root and a free particle may be exchanged. -/
theorem swapK {d n : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (x y : Space d) (Y : Fin n → Space d) :
    pinnedK f x (Fin.cons y Y : Fin (n+1) → Space d) =
      pinnedK f y (Fin.cons x Y : Fin (n+1) → Space d) := by
  let A := fun i : Fin (n+1) => (Fin.cons y Y : Fin (n+1) → Space d) i - x
  let p := some (0 : Fin (n+1))
  have he : ShiftRoot.reroot p d A =
      (fun i => (Fin.cons x Y : Fin (n+1) → Space d) i - y) := by
    funext i
    change pinned (ShiftRoot.reroot p d A) (some i) = _
    rw [ShiftRoot.pinned_reroot]
    cases i using Fin.cases with
    | zero => simp [p,pinned,A]
    | succ j =>
      rw [Attachment.off_root (Fin.succ_ne_zero j)]
      simp [pinned,p,A]
  rw [pinnedK,pinnedK,← he,ShiftRoot.kernel_swap hf]

end
end MayerRatios.Front
