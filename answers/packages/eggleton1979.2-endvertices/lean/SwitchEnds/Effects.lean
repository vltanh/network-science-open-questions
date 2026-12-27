module

public import SwitchEnds.Orbit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchEnds

variable {D V : Type} {I A : Type}

def diff (n m : I → ℕ) : I → ℤ := fun i => (m i : ℤ) - n i

theorem diff_eq {n m u : I → ℕ} : diff n m = diff n u ↔ m = u := by
  constructor
  · intro h
    funext i
    have e := congrFun h i
    unfold diff at e
    omega
  · exact fun h => by rw [h]

theorem diff_zero {n m : I → ℕ} : diff n m = 0 ↔ n = m := by
  have eq : diff n n = 0 := by ext i; simp [diff]
  rw [← eq, diff_eq, eq_comm]

theorem change_eq {a : Rule I} {n : I → ℕ} (h : Fits a n) :
    change a = diff n (target a n) := by
  funext i
  have := h i
  unfold diff target change
  omega

theorem from_neighbor {R : A → Rule I} {n m : I → ℕ} (h : Neighbor R n m) :
    diff n m ∈ Effects R n := by
  obtain ⟨ne, a, ha, rfl⟩ := h
  exact ⟨fun e => ne (diff_zero.mp e), a, ha, change_eq ha⟩

theorem from_effect {R : A → Rule I} {n : I → ℕ} {v : I → ℤ} (h : v ∈ Effects R n) :
    ∃ m, Neighbor R n m ∧ v = diff n m := by
  obtain ⟨ne, a, ha, rfl⟩ := h
  have e := change_eq ha
  exact ⟨_, ⟨fun eq => ne (e.trans (diff_zero.mpr eq)), a, ha, rfl⟩, e⟩

/-- Distinct nonzero signed changes correspond bijectively to neighbors. See `thm:signature`. -/
theorem signature (R : A → Rule I) (n : I → ℕ) :
    (∃! m, Neighbor R n m) ↔ ∃! v, v ∈ Effects R n := by
  constructor
  · rintro ⟨m, yes, one⟩
    refine ⟨_, from_neighbor yes, ?_⟩
    intro v hv
    obtain ⟨u, hu, rfl⟩ := from_effect hv
    exact diff_eq.mpr (one u hu)
  · rintro ⟨v, yes, one⟩
    obtain ⟨m, hm, rfl⟩ := from_effect yes
    exact ⟨_, hm, fun u hu => diff_eq.mp (one _ (from_neighbor hu))⟩

theorem fits_clip {a : Rule I} {n : I → ℕ} (b : ∀ i, a.take i ≤ 2) :
    Fits a (clip 2 n) ↔ Fits a n := by
  simp [Fits, clip, le_min_iff, b]

/-- The enabled changes depend only on counts truncated at two. See `thm:threshold`. -/
theorem threshold {R : A → Rule I} (h : Bounded R) (n : I → ℕ) :
    Effects R (clip 2 n) = Effects R n := by
  ext v
  simp only [Effects, Set.mem_ofPred_eq, fits_clip (h _)]

end SwitchEnds
