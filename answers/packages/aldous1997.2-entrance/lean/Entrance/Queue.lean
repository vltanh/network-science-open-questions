module

public import Entrance.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Entrance

variable {V : Type} [Fintype V]

private lemma marks_mono (a : V → ℝ) {u v : ℝ} (h : u ≤ v) :
    marked a u ⊆ marked a v := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans h⟩

private lemma work_mono (a y : V → ℝ) (hy : ∀ i, 0 ≤ y i) : Monotone (work y a) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (marks_mono a h) (fun i _ _ => hy i)

/-- The iterated service horizon gives the first time the workload reaches the level. See `lem:queue`. -/
theorem queueIdentity (I : Type) [Fintype I] (y a : I → ℝ) (s q : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : 0 ≤ s) (hq : 0 < q) :
    ∃ n ≤ Fintype.card I + 1,
      work y a (horizon y a s q n) - q * horizon y a s q n = -s ∧
      IsLeast {u : ℝ | 0 ≤ u ∧ work y a u - q * u ≤ -s} (horizon y a s q n) := by
  let w := horizon y a s q
  have w0 : w 0 = s/q := rfl
  have ws : ∀ n, w (n+1) = (s + work y a (w n))/q := fun _ => rfl
  have pos : ∀ u, 0 ≤ work y a u := fun _ => sum_nonneg fun i _ => hy i
  have grow (n : ℕ) : w n ≤ w (n+1) := by
    induction n with
    | zero =>
      rw [ws, w0]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (pos _)) hq.le
    | succ n ih =>
      rw [ws (n+1)]
      exact (ws n).le.trans (div_le_div_of_nonneg_right (add_le_add_right (work_mono a y hy ih) s) hq.le)
  have stop : ∃ n ≤ Fintype.card I, w (n+1) = w (n+1+1) := by
    by_contra! h
    have step (n : ℕ) (hn : n ≤ Fintype.card I) :
        (marked a (w n)).card < (marked a (w (n+1))).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨marks_mono a (grow n), ?_⟩)
      intro eq
      apply h n hn
      calc
        w (n+1) = (s + work y a (w n))/q := ws n
        _ = (s + work y a (w (n+1)))/q := by unfold work; rw [eq]
        _ = w (n+1+1) := (ws _).symm
    have lb (n : ℕ) (hn : n ≤ Fintype.card I) : n ≤ (marked a (w n)).card := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk := Nat.le_of_succ_le hn
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk) (step k hk))
    exact (not_lt_of_ge (card_le_univ _))
      (lt_of_le_of_lt (lb _ le_rfl) (step _ le_rfl))
  obtain ⟨k,hk,eq⟩ := stop
  have fixed : work y a (w (k+1)) - q*w (k+1) = -s := by
    rw [ws (k+1), eq_div_iff hq.ne'] at eq
    linarith
  have nn : 0 ≤ w (k+1) := by
    rw [ws]
    exact div_nonneg (add_nonneg hs (pos _)) hq.le
  refine ⟨k+1,Nat.succ_le_succ hk,fixed,⟨nn,fixed.le⟩,?_⟩
  intro u hu
  have hb := hu.2
  have ub (n : ℕ) : w n ≤ u := by
    induction n with
    | zero =>
      rw [w0,div_le_iff₀ hq]
      linarith [pos u]
    | succ n ih =>
      rw [ws,div_le_iff₀ hq]
      linarith [work_mono a y hy ih]
  exact ub _

end Entrance
