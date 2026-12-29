module

public import Broom.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Broom

variable {V : Type} [Fintype V]

private lemma first {x p y b : ℝ} {r h : ℕ → ℝ} (H : Profile x r h)
    {i : ℕ} (e : p+b ≤ x*y) (hb : r i * y ≤ b) :
    r (i+1) * p ≤ y := by
  have a : p ≤ (x-r i)*y := by linarith
  have c := mul_le_mul_of_nonneg_left a (H.rp (i+1))
  rwa [← mul_assoc, H.step, one_mul] at c

/-- Path comparisons for the child weights and total mass in a rooted forest. See `lem:tree`. -/
theorem tree (x : ℝ) (r h : ℕ → ℝ) (H : Profile x r h)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    r (k+m) * p ≤ a ∧ h (k+m) * p ≤ a+s := by
  induction F with
  | nil => simp [H.rz, H.hz]
  | @cons p y a b s t i j k m hp hy e _ _ I J =>
    have U := first H e I.1
    have V : h (i+j+1) * p ≤ y+(b+t) := by
      rw [H.mass]
      have o := mul_le_mul_of_nonneg_right U (add_nonneg zero_le_one (H.hp (i+j)))
      linarith [I.2]
    rw [show k+1+(i+j+m) = (i+j+1)+(k+m) by omega]
    constructor
    · linarith [mul_le_mul_of_nonneg_right (H.rs (i+j+1) (k+m)) hp, J.1]
    · linarith [mul_le_mul_of_nonneg_right (H.hs (i+j+1) (k+m)) hp, J.2]

/-- Decreasing increments starting at zero imply subadditivity. See `lem:merge`. -/
theorem merge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : Antitone (fun i => f (i+1) - f i)) : SubAdd f := by
  intro i j
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    have e := hd (show j ≤ i+j by omega)
    dsimp at e
    rw [← Nat.add_assoc]
    linarith

end Broom
