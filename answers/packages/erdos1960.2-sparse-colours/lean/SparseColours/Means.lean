module

public import SparseColours.Definitions

/-! Averaging identities and monotonicity for the occurrence process. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

theorem avg_add (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

theorem avg_sub (f g : A → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

theorem avg_mul (f : A → ℝ) (c : ℝ) : avg (fun a => f a * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul, mul_assoc]

theorem mul_avg (c : ℝ) (f : A → ℝ) : avg (fun a => c * f a) = c * avg f := by
  simp only [avg, ← Finset.mul_sum]
  ring

@[simp] theorem avg_zero : avg (fun _ : A => (0 : ℝ)) = 0 := by
  simp [avg]

@[simp] theorem avg_const [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [avg]

theorem avg_comm (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem avg_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

theorem avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  avg_zero (A := A) ▸ avg_le (f := fun _ => 0) h

theorem avg_sum {ι : Type*} (s : Finset ι) (f : A → ι → ℝ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem draws_nonneg {G : Multiset E → ℝ} (h : ∀ x, 0 ≤ G x)
    (t : ℕ) (x : Multiset E) : 0 ≤ draws G t x := by
  induction t generalizing x with
  | zero => exact h x
  | succ t ih => exact avg_nonneg fun a => ih (a ::ₘ x)

theorem draws_anti {G : Multiset E → ℝ} (h : Antitone G) (t : ℕ) :
    Antitone (draws G t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro x y hxy
    exact avg_le fun a => ih (Multiset.cons_le_cons a hxy)

end

end SparseColours
