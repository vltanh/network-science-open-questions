module

public import Checkerboards.Mixed

public section

namespace Checkerboards
open Finset
variable {n : ℕ}

private theorem uniform_case (M : Board n n) (hn : 4 ≤ n)
    (clean : ¬∃ i j, mixed (offDiag n) M (n-2) i j) :
    count (offDiag n) M ≤ halfProduct n * halfProduct (n-2) ∧
    (count (offDiag n) M = halfProduct n * halfProduct (n-2) → Split (offDiag n) M (n-2)) := by
  have triple : ∀ i j k : Fin n, ∃ c, offDiag n i c = true ∧
      offDiag n j c = true ∧ offDiag n k c = true := by
    intro i j k
    have small : ({i,j,k} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      have := card_insert_le i ({j,k} : Finset (Fin n))
      have := card_insert_le j ({k} : Finset (Fin n))
      have := card_singleton k
      rw [card_fin]
      omega
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨c,?_⟩
    simpa [offDiag,ne_comm] using hc
  obtain ⟨r,co⟩ := coloring (by omega) off_size triple clean
  exact color_bound (fun _ _ h ↦ (off_size _ _ h).le) co (by omega)

private theorem mixed_strict (M : Board n n) (hn : 6 ≤ n)
    (bad : ∃ i j, mixed (offDiag n) M (n-2) i j) :
    count (offDiag n) M < halfProduct n * halfProduct (n-2) := by
  have h := (loopless_gap M (by omega) bad).trans_lt (strict_gap n hn)
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)

theorem loopless (M : Board n n) (hn : 4 ≤ n) :
    count (offDiag n) M ≤ halfProduct n * halfProduct (n-2) := by
  by_cases bad : ∃ i j, mixed (offDiag n) M (n-2) i j
  · by_cases large : 6 ≤ n
    · exact (mixed_strict M large bad).le
    have base := masked (M:=M) (G:=offDiag n) (q:=n-2) (fun _ _ h ↦ (off_size _ _ h).le)
    have col := margin_bound (M:=M) (G:=offDiag n) (n-1) (fun c ↦ (off_column c).le)
    rcases show n=4 ∨ n=5 by omega with rfl | rfl
    · norm_num [halfProduct] at base col ⊢
      omega
    have h := loopless_gap M le_rfl bad
    norm_num [halfProduct] at h ⊢
    omega
  exact (uniform_case M hn bad).1

theorem loopless_equality (M : Board n n) (hn : 6 ≤ n) :
    count (offDiag n) M = halfProduct n * halfProduct (n-2) ↔
      Split (offDiag n) M (n-2) := by
  refine ⟨fun e ↦ ?_,split_count⟩
  have clean : ¬∃ i j, mixed (offDiag n) M (n-2) i j :=
    fun bad ↦ (mixed_strict M hn bad).ne e
  exact (uniform_case M (by omega) clean).2 e

end Checkerboards
