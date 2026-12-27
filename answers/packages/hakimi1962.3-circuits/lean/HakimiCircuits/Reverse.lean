module

public import HakimiCircuits.Rounding

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

theorem paths_end (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V) (hst : s ≠ t) :
    paths A V s t = ∑ j ∈ V.erase t, A t j * paths A (V.erase t) s j := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    have ht' : t ∈ V.erase s := mem_erase.mpr ⟨(Ne.symm hst),ht⟩
    have hs' : s ∈ V.erase t := mem_erase.mpr ⟨hst,hs⟩
    rw [paths_step A hs hst, ← sum_erase_add _ _ ht', ← sum_erase_add _ _ hs',
      paths_refl, paths_refl, hg.symm s t, erase_right_comm (a:=t) (b:=s)]
    congr 1
    calc
      _ = ∑ i ∈ (V.erase s).erase t, ∑ j ∈ (V.erase s).erase t,
          A s i * (A t j * paths A ((V.erase s).erase t) i j) := by
        apply sum_congr rfl
        intro i hi
        rw [ih _ (erase_ssubset hs) (mem_of_mem_erase hi) ht'
          (ne_of_mem_erase hi),mul_sum]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        have hh := ne_of_mem_erase (mem_of_mem_erase hj)
        rw [paths_step A hs' hh.symm,erase_right_comm (a:=t) (b:=s),mul_sum]
        apply sum_congr rfl
        intro i _
        ring

theorem paths_reverse (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V) :
    paths A V s t = paths A V t s := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hst : s=t
    · rw [hst]
    have ht' : t ∈ V.erase s := mem_erase.mpr ⟨(Ne.symm hst),ht⟩
    rw [paths_step A hs hst,paths_end hg ht hs (Ne.symm hst)]
    apply sum_congr rfl
    intro i hi
    rw [ih _ (erase_ssubset hs) hi ht']

theorem paths_single (hs : s ∈ V) (hst : s ≠ t) (hi : i ∈ V.erase s)
    (he : A s i = row A V s) :
    paths A V s t = A s i * paths A (V.erase s) i t := by
  rw [paths_step A hs hst]
  apply sum_eq_single_of_mem _ hi
  intro j hj hji
  have hrow : row A (V.erase i) s = 0 := by
    have := row_erase (A:=A) (y:=s) (mem_of_mem_erase hi)
    omega
  have hh := row_upper (A:=A) (x:=s) (show j ∈ V.erase i from
    mem_erase.mpr ⟨hji,mem_of_mem_erase hj⟩)
  rw [show A s j = 0 by omega,zero_mul]

end HakimiCircuits
