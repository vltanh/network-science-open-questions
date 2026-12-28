module

public import KernelParity.Connectivity

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


variable {n : ℕ} {G : Graph n} {x : Fin n} (y : Fin (n+1))

lemma inserted_forced (h : Mixed G x) :
    Forced (expand G x y) (y.succAbove x) y := by
  simpa [Forced,Mixed] using h

lemma retained_forced (h : Mixed G x) (i j : Fin n) :
    Forced (expand G x y) (y.succAbove i) (y.succAbove j) ↔ Forced G i j := by
  by_cases hi : i = x
  · subst i
    simp [Forced,ne_of_gt h.2]
  by_cases hj : j = x
  · subst j
    simp [Forced,ne_of_gt h.1]
  simp [Forced,hi,hj]

lemma anchor_new (G : Graph n) (x : Fin n) : ¬ Anchor (expand G x y) y := by
  simp [Anchor,Mixed,Forced]

lemma anchor_retained (h : Mixed G x) (i : Fin n) :
    Anchor (expand G x y) (y.succAbove i) ↔ Anchor G i := by
  by_cases hi : i = x
  · subst i
    exact iff_of_true (Or.inr ⟨y,inserted_forced y h⟩) (Or.inl h)
  have hm : Mixed (expand G x y) (y.succAbove i) ↔ Mixed G i := by
    simp [Mixed,hi]
  refine or_congr hm ⟨?_,?_⟩
  · rintro ⟨j,hj⟩
    have hy : j ≠ y := by
      rintro rfl
      have he := hj.2.2.1
      simp [hi] at he
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hy
    exact ⟨k,(retained_forced y h i k).mp hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨y.succAbove j,(retained_forced y h i j).mpr hj⟩

/-- The inserted pair is forced and the original anchor order is unchanged. See `lem:first`. -/
theorem split_first {n : ℕ} {G : Graph n} {x : Fin n} (y : Fin (n+1))
    (h : Mixed G x) :
    Forced (expand G x y) (y.succAbove x) y ∧
    (First (expand G x y) (y.succAbove x) ↔ First G x) := by
  refine ⟨inserted_forced y h,?_⟩
  constructor
  · intro hf
    refine ⟨Or.inl h,fun i hi => ?_⟩
    exact Fin.succAbove_le_succAbove_iff.mp (hf.2 _ ((anchor_retained y h i).mpr hi))
  · intro hf
    refine ⟨Or.inr ⟨y,inserted_forced y h⟩,?_⟩
    refine Fin.succAboveCases y (fun hh => False.elim (anchor_new y G x hh)) ?_
    exact fun i hi => Fin.succAbove_le_succAbove_iff.mpr
      (hf.2 _ ((anchor_retained y h i).mp hi))

end KernelParity
