module

public import PositiveDiameter.Capping

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {n : ℕ} {P : Profile V n} {x y : V}

lemma Profile.forward (hn : 3 ≤ n) {t : ℕ} (h : P.target y = P.level x + (t+1)) :
    Walk P.permits x y (t+1) := by
  induction t generalizing y with
  | zero =>
    have he : x ≠ y := by
      intro e
      subst y
      unfold target at h
      split at h
      · next hxt =>
        by_cases htr : P.terminal = P.root
        · rw [hxt, htr, P.initial] at h
          omega
        · rw [hxt, P.finalLevel htr] at h
          omega
      · omega
    exact Walk.single ⟨he, h.le⟩
  | succ t ih =>
    have hb := (P.bounded y).2
    obtain ⟨z, hz⟩ := P.filled (P.level x + (t+1)) (by omega) (by omega)
    have ht := (P.internal (x := z) (by omega)).2.2
    have he : z ≠ y := by intro e; subst z; omega
    exact .next (ih (ht.trans hz)) ⟨he, by omega⟩

theorem completion (P : Profile V n) (hn : 3 ≤ n) : Exact P.permits n := by
  have hl : Loopless P.permits := fun _ h => h.1 rfl
  refine (exact_iff (by omega) hl).mpr ⟨?_, P, fun _ _ => id⟩
  intro x y
  by_cases h : P.level x < P.target y
  · have hb := (P.bounded y).2
    exact ⟨P.target y - P.level x - 1 + 1, by omega, by omega, Profile.forward hn (by omega)⟩
  by_cases he : x = y
  · subst y
    have hb := (P.bounded x).1
    have hz : ∃ z, (0 < P.level z ∧ P.level z < n) ∧
        (P.level z = P.level x + 1 ∨ P.level z + 1 = P.level x) := by
      by_cases hh : P.level x + 1 < n
      · obtain ⟨z, hz⟩ := P.filled (P.level x + 1) (by omega) hh
        exact ⟨z, by omega⟩
      · obtain ⟨z, hz⟩ := P.filled (P.level x - 1) (by omega) (by omega)
        exact ⟨z, by omega⟩
    obtain ⟨z, hi, hz⟩ := hz
    have ht := (P.internal hi).2.2
    have he : x ≠ z := by intro e; subst z; omega
    exact ⟨2, by omega, by omega, .next (.single ⟨he, by omega⟩) ⟨he.symm, by omega⟩⟩
  · exact ⟨1, by omega, by omega, .single ⟨he, by omega⟩⟩

theorem completed_size [Fintype V] (P : Profile V n) (hn : 3 ≤ n) (hm : n < Fintype.card V) :
    size P.permits = upper (Fintype.card V) n ↔
      P.gaps = ∅ ∧ (n = 3 ∨ P.terminal ≠ P.root) := by
  have hh : P.holes P.permits = ∅ := by ext; simp [Profile.holes]
  simpa only [hh, true_and, eq_self] using
    maximum_iff hn hm (show P.Fits P.permits from fun _ _ => id)

end PositiveDiameter
