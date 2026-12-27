module

public import HakimiBonds.Pendant
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

def remainder (d : ℕ → ℕ) (x y z : ℕ) := d z - if z=y then d x else 0

theorem remainder_sum (hx : x ∈ V) (hy : y ∈ V.erase x) (hxy : d x ≤ d y) :
    ∑ z ∈ V.erase x, remainder d x y z + 2*d x = ∑ z ∈ V, d z := by
  have hp := sum_erase_add V d hx
  have hq := sum_erase_add (V.erase x) d hy
  have hr := sum_erase_add (V.erase x) (remainder d x y) hy
  have hs : ∑ z ∈ (V.erase x).erase y, remainder d x y z =
      ∑ z ∈ (V.erase x).erase y, d z := by
    exact sum_congr rfl fun z hz => by simp [remainder,(mem_erase.mp hz).1]
  rw [hs] at hr
  have ht : remainder d x y y = d y - d x := by simp [remainder]
  omega

theorem restore_zero (hx : x ∈ V) (he : d x = 0)
    (h : Realizes A (V.erase x) d) :
    ∃ B, Realizes B V d ∧ beta B V ≤ beta A (V.erase x) := by
  let B := restrict A (V.erase x)
  have hb : Undirected B := h.1.restrict _
  refine ⟨B,⟨hb,?_⟩,?_⟩
  · intro z hz
    rw [row_restrict (erase_subset x V)]
    by_cases e : z=x
    · simp [e,he]
    have hm := mem_erase.mpr ⟨e,hz⟩
    simp [hm,h.2 z hm]
  have ho := beta_isolate hb (notMem_erase x V) (fun z _ => by simp [B,restrict])
  rw [insert_erase hx] at ho
  exact ho.trans (beta_restrict Subset.rfl)

theorem restore_pendant (hx : x ∈ V) (hy : y ∈ V.erase x) (hxy : d x ≤ d y)
    (h : Realizes A (V.erase x) (remainder d x y)) :
    ∃ B, Realizes B V d ∧ beta B V ≤ beta A (V.erase x) + 1 := by
  let J : Adj := fun i j => d x * edge x y i j
  have hne := (mem_erase.mp hy).1
  have ho := edge_ok hne.symm
  have hj : Undirected J := ⟨fun i j => by simp [J,ho.symm i j],
    fun z => by simp [J,ho.diag]⟩
  let B := plus (restrict A (V.erase x)) J
  have hb : Undirected B := (h.1.restrict _).plus hj
  refine ⟨B,⟨hb,?_⟩,?_⟩
  · intro z hz
    have hu : row J V z = d x * pin x y z := by
      rw [← edge_row hx (mem_of_mem_erase hy)]
      simp only [row,J,mul_sum]
    rw [row_plus,row_restrict (erase_subset x V),hu]
    by_cases hzx : z=x
    · simp [hzx,pin]
    have hm := mem_erase.mpr ⟨hzx,hz⟩
    rw [ite_eq_left hm,h.2 z hm]
    by_cases hzy : z=y
    · simp [hzy,remainder,pin,Nat.sub_add_cancel hxy]
    simp [remainder,pin,hzx,hzy]
  have hp : Pendant B (V.erase x) x y := by
    intro z hz hz'
    by_contra hn
    simp [B,plus,restrict,J,edge,hn,hne.symm] at hz'
  have hg := beta_pendant hb (notMem_erase x V) hp
  rw [insert_erase hx] at hg
  apply hg.trans
  exact Nat.add_le_add_right (beta_mono (by
    intro p he
    obtain ⟨hi,hj,hn,he'⟩ := mem_support.mp he
    have he₁ := (mem_erase.mp hi).1
    have he₂ := (mem_erase.mp hj).1
    simp [B,plus,restrict,hi,hj,J,edge,he₁,he₂] at he'
    exact mem_support.mpr ⟨hi,hj,hn,he'⟩)) _

end HakimiBonds
