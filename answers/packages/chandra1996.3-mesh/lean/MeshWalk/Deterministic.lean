module

public import MeshWalk.Defs

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace MeshWalk


/-- Combine the number of discovery steps with the internal degree budget. See `lem:count`. -/
theorem discoveryCost (n D t i : ℕ)
    (ht : 2*n + i ≤ t+4) (hi : n ≤ (D-1)*i+2) :
    (D-1)*(2*n) + n ≤ (D-1)*(t+4)+2 := by
  have h := Nat.mul_le_mul_left (D-1) ht
  rw [Nat.mul_add] at h
  omega

/-- A projected walk meeting every floor needs a large signed prefix. See `thm:energy`. -/
theorem necessaryEnergy {X T : Type} [Fintype X] [Fintype T] [Nonempty T]
    (k : ℤ) (a : T → X → ℤ) (hk : 1 ≤ k) (ha : allFloors k a)
    (s : X → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (B E : ℝ) (h : ∀ t, (height (a t) s : ℝ)^2 ≤ B^2*E) :
    ((k:ℝ)-1)^2 ≤ 4 * B^2 * E := by
  obtain ⟨u,_,hmin⟩ := Finset.exists_min_image univ (fun t => height (a t) s)
    Finset.univ_nonempty
  obtain ⟨v,hv⟩ := ha s hs (height (a u) s - 1)
  have hpos : 0 < height (a v) s - (height (a u) s - 1) := by
    have hb : height (a u) s ≤ height (a v) s := hmin v (mem_univ _)
    omega
  have hle := Int.le_of_dvd hpos hv
  have hw : (k:ℝ)-1 ≤ (height (a v) s : ℝ) - height (a u) s := by
    exact_mod_cast (show k-1 ≤ height (a v) s - height (a u) s by omega)
  have hk' : 0 ≤ (k:ℝ)-1 := by exact_mod_cast (show 0 ≤ k-1 by omega)
  have hd := (sq_le_sq₀ hk' (hk'.trans hw)).mpr hw
  linarith only [hd, h v, h u, sq_nonneg ((height (a v) s : ℝ) + height (a u) s)]

end MeshWalk
