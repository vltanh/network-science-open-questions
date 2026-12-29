module

public import WideFlow.Counting

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WideFlow



/-- The signed change when correcting an error component is supported on its boundary. See `lem:edge`. -/
theorem edgeChange {V : Type} [DecidableEq V] (A Y : V → Bool)
    (C : Finset V) (e : V × V) (h : closedError A Y C e) :
    edge Y e - edge (switch Y C) e = boundary C e * (1 - 2*edge A e) := by
  rcases e with ⟨u,v⟩
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
    cases au : A u <;> cases av : A v <;> cases yu : Y u <;> cases yv : Y v <;>
    simp [edge, switch, boundary, closedError, hu, hv, au, av, yu, yv] at h ⊢

/-- The gain for a closed union of errors is its signed boundary sum. See `thm:gain`. -/
theorem gain {V : Type} [DecidableEq V] (E : Finset (V × V))
    (A Y : V → Bool) (C : Finset V) (h : ∀ e ∈ E, closedError A Y C e) :
    cut E Y - cut E (switch Y C) =
      ∑ e ∈ E, boundary C e * (1 - 2*edge A e) := by
  unfold cut
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun e he => edgeChange A Y C e (h e he))

/-- A sparse union of closed errors has many marked incidences. See `thm:mark`. -/
theorem marks {V : Type} [DecidableEq V] (E : Finset (V × V))
    (A Y : V → Bool) (C : Finset V) (e t : ℤ) (hy : stable E Y)
    (h : ∀ z ∈ E, closedError A Y C z)
    (hb : 3*(C.card : ℤ) - 2*e - 2*t ≤
      ∑ z ∈ E, boundary C z * (1 - 2*edge A z))
    (he : 10*e ≤ 11*(C.card : ℤ)) :
    (C.card : ℤ) ≤ 4*t := by
  have hC := hy C
  rw [gain E A Y C h] at hC
  linarith [show 0 ≤ (C.card : ℤ) by positivity]

/-- Opposite marked vertices compensate a tree move with a strict saving. See `lem:tree`. -/
theorem hiddenTree (s d b other : ℤ)
    (h : other ≤ b - (d*s-2*(s-1)) + (d-2)*s) : other < b := by
  linarith

/-- A protected set stays closed in the host enlarged by the red vertices. See `lem:color`. -/
theorem isolation {V : Type} [DecidableEq V] (R : V → V → Prop)
    (F T X U : Finset V)
    (hhost : masks R F T)
    (htouch : ∀ x ∈ X, ∀ y ∈ F, R x y → y ∈ T)
    (hcolor : ∀ x ∈ X ∪ T, ∀ y ∈ U, R x y → y ∈ X) :
    masks R (F ∪ U) (X ∪ T) := by
  intro x hx y hy he
  rcases mem_union.mp hy with hy|hy
  · apply mem_union_right
    rcases mem_union.mp hx with hx|hx
    · exact htouch x hx y hy he
    · exact hhost x hx y hy he
  · exact mem_union_left _ (hcolor x hx y hy he)

/-- The imbalance penalty costs at most the degree times the omitted error count. See `lem:round`. -/
theorem rounding (b d h k c out : ℤ) (hd : 0 ≤ d)
    (hc : c ≤ b+d*h) (hk : -h ≤ k ∧ k ≤ h)
    (ho : out ≤ c + d*|k|) : out ≤ b + 2*d*h := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mpr hk) hd
  linarith

end WideFlow
