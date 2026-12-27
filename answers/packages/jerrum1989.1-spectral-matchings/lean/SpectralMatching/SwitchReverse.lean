module

public import SpectralMatching.SwitchWalk

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {σ : V → V} {F : Finset V} {x z : V}

namespace Switching

theorem ends_meet (hi : Function.Involutive σ) (n : ℕ)
    (h : x ∈ insert z (insert (σ z) F)) : bridge P σ (n+1) F x z = 0 := by
  simp only [mem_insert] at h
  rcases h with h|h|h
  · subst x
    exact no_return n
  · subst x
    rw [bridge, hi z]
    split
    · rfl
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (forbidden_end n (by simp))
  · exact blocked _ h

theorem last_step (hi : Function.Involutive σ) (n : ℕ) (hz : z ∉ F) (x : V) :
    bridge P σ (n+1) F x z =
      ∑ y, bridge P σ n (insert z (insert (σ z) F)) x y * P y (σ z) := by
  induction n generalizing F x with
  | zero =>
    by_cases hx : x ∈ insert z (insert (σ z) F)
    · rw [ends_meet hi 0 hx]
      simp [blocked _ hx]
    have hx' := hx
    simp only [mem_insert, not_or] at hx'
    have ne : z ≠ σ x := fun he => hx'.2.1 (by rw [he, hi x])
    have hy : z ∉ insert x (insert (σ x) F) := by simp [hz, Ne.symm hx'.1, ne]
    rw [bridge, ite_eq_right hx'.2.2, sum_eq_single z, sum_eq_single x]
    · simp [bridge, hx, hy]
    · intro y _ h
      simp [bridge, h.symm]
    · simp
    · intro y _ h
      simp [bridge, h]
    · simp
  | succ n ih =>
    by_cases hx : x ∈ insert z (insert (σ z) F)
    · rw [ends_meet hi _ hx]
      simp [blocked _ hx]
    have hx' := hx
    simp only [mem_insert, not_or] at hx'
    have ne : z ≠ σ x := fun he => hx'.2.1 (by rw [he, hi x])
    have hy : z ∉ insert x (insert (σ x) F) := by simp [hz, Ne.symm hx'.1, ne]
    have re : insert z (insert (σ z) (insert x (insert (σ x) F))) =
        insert x (insert (σ x) (insert z (insert (σ z) F))) := by
      ext w
      simp only [mem_insert, or_left_comm]
    rw [bridge, ite_eq_right hx'.2.2]
    simp_rw [ih hy, re, fun y => bridge.eq_2 P σ (insert z (insert (σ z) F)) x y n,
      ite_eq_right hx, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]

end Switching

theorem Switching.bridge_reverse (sym : ∀ a b, P a b = P b a) (hi : Function.Involutive σ)
    (n : ℕ) (F : Finset V) (stable : ∀ a ∈ F, σ a ∈ F) (x z : V) :
    bridge P σ n F x z = bridge P σ n F (σ z) (σ x) := by
  induction n generalizing F x z with
  | zero =>
    have hf : σ z ∈ F ↔ z ∈ F :=
      ⟨fun h => by simpa only [hi z] using stable _ h, stable _⟩
    by_cases h : x = z
    · simp [bridge, h, hf]
    · simp [bridge, h, hi.injective.ne (Ne.symm h)]
  | succ n ih =>
    by_cases hz : z ∈ F
    · rw [Switching.forbidden_end _ hz, Switching.blocked _ (stable _ hz)]
    have hf : σ z ∉ F := fun h => hz (by simpa only [hi z] using stable _ h)
    have hh : ∀ a ∈ insert z (insert (σ z) F), σ a ∈ insert z (insert (σ z) F) := by
      intro a ha
      simp only [mem_insert] at ha
      rcases ha with ha|ha|ha
      · simp [ha]
      · simp [ha, hi z]
      · exact mem_insert_of_mem (mem_insert_of_mem (stable a ha))
    let e : V ≃ V := ⟨σ, σ, hi, hi⟩
    rw [Switching.last_step hi n hz, bridge, ite_eq_right hf, hi z, insert_comm (σ z) z F]
    rw [← e.sum_comp (fun w => P (σ z) (σ w) * bridge P σ n (insert z (insert (σ z) F)) w (σ x))]
    refine sum_congr rfl ?_
    intro y _
    change _ = P (σ z) (σ (σ y)) * bridge P σ n (insert z (insert (σ z) F)) (σ y) (σ x)
    rw [hi y, sym (σ z) y, ih _ hh, mul_comm]

end SpectralMatching
