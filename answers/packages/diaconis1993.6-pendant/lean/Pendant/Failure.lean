module

public import Pendant.Cut

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- A comparison constant must satisfy a finite bound at every filling. See `thm:ratio`. -/
theorem obstruction {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (t c : ℝ) (ht : 1 ≤ t)
    (hm : t^2 ≤ (Fintype.card V : ℝ)) (hc : 0 ≤ c)
    (h : ∀ a : ℝ, Controls (walkMass H) (walkEnergy H) a →
      Controls (sliceMass H k) (sliceEnergy H k) (c*a/(k+1))) :
    c*t*k*(Fintype.card V - 1 : ℝ) ≤ H.card*(t+2)*(k+1) := by
  have ht' : 0 < t := by linarith
  have hb := h _ (fastWalk H t ht hm)
  have hd := slowExclusion H k hk _ (by positivity) hb
  field_simp at hd
  linarith only [hd]

/-- Every proposed positive constant fails simultaneously for all particle counts above one on large cliques with a leaf. See `thm:failure`. -/
theorem noUniversal (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (k : ℕ), 0 < k → k < Fintype.card V →
        Controls (walkMass {h}) (walkEnergy {h}) (1/3) ∧
        ¬ Controls (sliceMass {h} k) (sliceEnergy {h} k) (c*(1/3)/(k+1)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1+6/c)
  refine ⟨M,?_⟩
  intro V _ _ hV h k hk hkm
  have hm : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  constructor
  · convert fastWalk ({h} : Finset V) 1 le_rfl (by simpa using hm) using 1
    norm_num
  · intro hg
    have hd := slowExclusion {h} k hkm _ (by positivity) hg
    rw [card_singleton,Nat.cast_one] at hd
    field_simp at hd
    have hM' : 6/c < (Fintype.card V:ℝ)-1 :=
      by linarith [show (M:ℝ) ≤ Fintype.card V by exact_mod_cast hV]
    have hb := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hM')
      (show (0:ℝ) < k by exact_mod_cast hk)
    linarith only [hd,hb,show (1:ℝ) ≤ k by exact_mod_cast hk]

end Pendant
