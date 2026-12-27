module

public import HakimiCircuits.Matrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

theorem paths_congr (hs : s ∈ V)
    (h : ∀ i ∈ V, ∀ j ∈ V, A i j = B i j) :
    paths A V s t = paths B V s t := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hst : s=t
    · simp [hst]
    rw [paths_step A hs hst, paths_step B hs hst]
    apply sum_congr rfl
    intro i hi
    rw [h _ hs _ (mem_of_mem_erase hi),ih _ (erase_ssubset hs) hi
       (fun a ha b hb => h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))]

theorem Undirected.prune (hg : Undirected A) (hs : s ∈ V) (hv : v ∈ V)
    (hsv : s ≠ v) (hvt : v ≠ t) (hd : row A V v ≤ 1) :
    paths A V s t = paths A (V.erase v) s t := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hst : s=t
    · simp [hst]
    have hv' : v ∈ V.erase s := mem_erase.mpr ⟨hsv.symm,hv⟩
    have hs' : s ∈ V.erase v := mem_erase.mpr ⟨hsv,hs⟩
    rw [paths_step A hs hst, paths_step A hs' hst,
      ← sum_erase_add _ _ hv', erase_right_comm (a:=v) (b:=s)]
    have hzero : A s v * paths A (V.erase s) v t = 0 := by
      by_cases he : A s v = 0
      · simp [he]
      have hv0 := row_erase (A:=A) (y:=v) hs
      rw [hg.symm v s] at hv0
      rw [paths_zero hv' hvt (by omega), mul_zero]
    rw [hzero, add_zero]
    apply sum_congr rfl
    intro i hi
    have hh := (mem_erase.mp hi)
    have hd' : row A (V.erase s) v ≤ 1 := by
      have := row_erase (A:=A) (y:=v) hs
      omega
    rw [ih _ (erase_ssubset hs) hh.2 hv' hh.1 hd']

/-- Bypass an internal label with one edge to the start and one to the rest. -/
def bypass (A : Adj) (s v : ℕ) : Adj := fun i j =>
  A i j + if i=s ∧ j≠s then A v j else if j=s ∧ i≠s then A v i else 0

theorem Undirected.bypass (hg : Undirected A) (s v : ℕ) :
    Undirected (HakimiCircuits.bypass A s v) where
  symm := by
    intro i j
    by_cases hi : i=s <;> by_cases hj : j=s <;>
      simp [HakimiCircuits.bypass, hi, hj, hg.symm i j, hg.symm s j, hg.symm i s]
  diag := by intro i; simp [HakimiCircuits.bypass,hg.diag]

theorem bypass_rows (hg : Undirected A) (hs : s ∈ V) (hv : v ∈ V)
    (he : A s v = 1) (hd : row A V v = 2) (hi : i ≠ v) :
    row (bypass A s v) (V.erase v) i = row A V i := by
  have hsv : s ≠ v := by intro h; subst v; rw [hg.diag] at he; omega
  have hmem : s ∈ V.erase v := mem_erase.mpr ⟨hsv,hs⟩
  have hc := row_erase (A:=A) (y:=i) hv
  by_cases hit : i=s
  · subst i
    have hvv := hg.own hv
    have hvs := row_erase (A:=A) (y:=v) hmem
    rw [hg.symm v s,he,hvv,hd] at hvs
    have hrow : row (bypass A s v) (V.erase v) s =
        row A (V.erase v) s + row A ((V.erase v).erase s) v := by
      unfold row
      rw [← sum_erase_add _ (bypass A s v s) hmem, (hg.bypass s v).diag,
          add_zero, ← sum_erase_add _ (A s) hmem,hg.diag,add_zero,← sum_add_distrib]
      apply sum_congr rfl
      exact fun j hj => by simp [bypass,ne_of_mem_erase hj]
    omega
  · unfold row bypass
    simp only [hit,false_and,ite_false,sum_add_distrib]
    rw [hg.symm i v] at hc
    simp [hmem,hit,sum_ite_eq']
    exact hc

theorem bypass_paths (hg : Undirected A) (hs : s ∈ V) (hv : v ∈ V)
    (he : A s v = 1) (hd : row A V v = 2) (hvt : v ≠ t) (hst : s ≠ t) :
    paths A V s t = paths (bypass A s v) (V.erase v) s t := by
  have hsv : s ≠ v := by intro h; subst v; rw [hg.diag] at he; omega
  have hv' : v ∈ V.erase s := mem_erase.mpr ⟨hsv.symm,hv⟩
  have hs' : s ∈ V.erase v := mem_erase.mpr ⟨hsv,hs⟩
  have hd1 : row A (V.erase s) v = 1 := by
    have := row_erase (A:=A) (y:=v) hs
    rw [hg.symm v s,he,hd] at this
    omega
  rw [paths_step A hs hst, paths_step _ hs' hst,
      ← sum_erase_add _ _ hv',erase_right_comm (a:=v) (b:=s),
      he,one_mul,paths_step A hv' hvt,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hjv,hj'⟩ := mem_erase.mp hj
  rw [hg.prune hj' hv' hjv hvt hd1.le]
  have hh : paths A ((V.erase s).erase v) j t =
      paths (bypass A s v) ((V.erase s).erase v) j t := by
    apply paths_congr hj
    intro a ha b hb
    simp [bypass,ne_of_mem_erase (mem_of_mem_erase ha),
      ne_of_mem_erase (mem_of_mem_erase hb)]
  rw [hh,← add_mul]
  simp [bypass,ne_of_mem_erase hj']

end HakimiCircuits
