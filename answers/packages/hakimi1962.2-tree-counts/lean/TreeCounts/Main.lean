module

public import TreeCounts.Calibrate

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ}

/-- A nonnegative real realization of prescribed degrees. -/
structure Realizes (d : V → ℕ) (X : Matrix V V ℝ) : Prop where
  symm : X.IsHermitian
  loopless : ∀ i, X i i = 0
  nonneg : ∀ i j, 0 ≤ X i j
  rows : ∀ i, degree X i = d i

/-- Maximal tree count among the integral realizations. -/
structure Winner (d : V → ℕ) (h : V) (X : Matrix V V ℝ) : Prop extends Realizes d X where
  integral : Whole X
  greatest : ∀ Y, Realizes d Y → Whole Y → count h Y ≤ count h X

lemma same_rows (h : Calibrated p d) (X : Matrix V V ℝ) :
    Realizes d X ↔ Feasible p X := by
  constructor
  · intro hx
    exact ⟨hx.symm,hx.loopless,hx.nonneg,fun i => (hx.rows i).trans (h.prescribed i).symm⟩
  intro hx
  exact ⟨hx.symm,hx.loopless,hx.nonneg,fun i => (hx.rows i).trans (h.prescribed i)⟩

omit [DecidableEq V] in
lemma finite_candidates (d : V → ℕ) :
    Set.Finite {X : Matrix V V ℝ | Realizes d X ∧ Whole X} := by
  let f (z : V → V → ℤ) : Matrix V V ℝ := Matrix.of fun i j => (z i j : ℝ)
  have hf (i : V) : {z : V → ℤ | ∀ j, z j ∈ Set.Icc (0:ℤ) (d i)}.Finite :=
    Set.Finite.pi' fun j => Set.finite_Icc _ _
  have ht := (Set.Finite.pi' hf).image f
  apply ht.subset
  rintro X ⟨hx,hw⟩
  choose z hz using hw
  refine ⟨z,fun i j => ?_,?_⟩
  · have hh := single_le_sum (f := X i) (fun _ _ => hx.nonneg _ _) (mem_univ j)
    change X i j ≤ degree X i at hh
    rw [hx.rows,hz] at hh
    have hl := hx.nonneg i j
    rw [hz] at hl
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩
  ext i j
  exact (hz i j).symm

theorem winner_exists (hc : Calibrated p d) (h : V) : ∃ X, Winner d h X := by
  have ht := finite_candidates d
  obtain ⟨Y,hy,hw,_⟩ := round_centre hc
  have hn : ht.toFinset.Nonempty :=
    ⟨Y,ht.mem_toFinset.mpr ⟨(same_rows hc _).mpr hy,hw⟩⟩
  obtain ⟨X,hx,hm⟩ := exists_max_image _ (count h) hn
  obtain ⟨hr,hi⟩ := ht.mem_toFinset.mp hx
  exact ⟨X,hr,hi, fun Z hz hw => hm Z (ht.mem_toFinset.mpr ⟨hz,hw⟩)⟩

theorem proximity (hd : Interior d) (h : V) :
    ∃ p, Calibrated p d ∧ Realizes d (centre p) ∧
      (∀ X, Realizes d X → X ≠ centre p → count h X < count h (centre p)) ∧
      (∃ X, Winner d h X) ∧
      (∀ X, Winner d h X → ∀ i j, |X i j - centre p i j| ≤ 18 * pairs V) := by
  have : Nonempty V := ⟨h⟩
  obtain ⟨p,hp⟩ := calibrate hd
  refine ⟨p,hp,(same_rows hp _).mpr (centre_feasible p),?_,winner_exists hp h,?_⟩
  · exact fun X hx => strict_centre h hp.pos ((same_rows hp X).mp hx)
  intro X hx
  have hm : Maximizes p h X :=
    ⟨(same_rows hp X).mp hx.toRealizes,hx.integral,
      fun Y hy => hx.greatest Y ((same_rows hp Y).mpr hy)⟩
  exact localization hp hm

end TreeCounts
