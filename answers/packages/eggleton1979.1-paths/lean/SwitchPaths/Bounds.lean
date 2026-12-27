module

public import SwitchPaths.Inventory

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchPaths

variable {I X : Type} [Fintype I]

theorem capacity (d : I → ℕ) (t : ℕ) :
    load d ≤ t ↔ (∀ i, d i ≤ t) ∧ (∑ i, d i) ≤ 2 * t := by
  simp only [load, max_le_iff, Finset.sup_le_iff, mem_univ, forall_const]
  apply and_congr_right
  intro h
  omega

theorem fits (d : I → ℕ) :
    (∀ i, d i ≤ load d) ∧ (∑ i, d i) ≤ 2 * load d :=
  (capacity d _).mp le_rfl

theorem load_zero (d : I → ℕ) : load d = 0 ↔ d = 0 := by
  constructor
  · intro h
    funext i
    have hi := (fits d).1 i
    rw [h] at hi
    exact Nat.eq_zero_of_le_zero hi
  · rintro rfl
    exact Nat.eq_zero_of_le_zero ((capacity _ _).mpr (by simp))

theorem load_mono {d e : I → ℕ} (h : ∀ i, d i ≤ e i) : load d ≤ load e :=
  (capacity d _).mpr ⟨fun i => (h i).trans ((fits e).1 i),
    (sum_le_sum (fun i _ => h i)).trans (fits e).2⟩

theorem increment {b : I → ℕ} (hb : Batch b) {d e : I → ℕ}
    (h : ∀ i, d i ≤ e i + b i) : load d ≤ load e + 1 := by
  apply (capacity d _).mpr
  constructor
  · intro i
    exact (h i).trans (Nat.add_le_add ((fits e).1 i) (hb.1 i))
  · have hs := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_add_distrib] at hs
    have := hb.2.2
    have := (fits e).2
    omega

theorem cost_step {n m : I → ℕ} (step : Move n m) (z : I → ℕ) :
    cost n z ≤ cost m z + 1 := by
  unfold cost
  obtain ⟨b, hb, h | h⟩ := step
  · subst m
    have le : load (z - n) ≤ load (z - (n + b)) + 1 := by
      apply increment hb
      intro i
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
    have de : load (n - z) ≤ load (n + b - z) := by
      apply load_mono
      intro i
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
    omega
  · subst n
    have le : load (m + b - z) ≤ load (m - z) + 1 := by
      apply increment hb
      intro i
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
    have de : load (z - (m + b)) ≤ load (z - m) := by
      apply load_mono
      intro i
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
    omega

/-- Separate lower bounds on the numbers of positive and negative moves. See `lem:lower`. -/
theorem lower {n m : I → ℕ} {t : ℕ} (w : Walk Move t n m) :
    cost n m ≤ t := by
  induction t generalizing n with
  | zero =>
    change n = m at w
    subst n
    simp [cost, load_zero, funext_iff]
  | succ t ih =>
    obtain ⟨z, s, p⟩ := (show ∃ z, Move n z ∧ Walk Move t z m from w)
    exact (cost_step s m).trans (Nat.add_le_add_right (ih p) 1)

end SwitchPaths
