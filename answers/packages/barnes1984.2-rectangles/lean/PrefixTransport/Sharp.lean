module

public import PrefixTransport.Optimal

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

variable {P : Problem} {x : Table}

private theorem row_nonneg (h : Nonnegative P x) {i j : ℕ}
    (hi : i < P.m) (hj : j ≤ P.n) : 0 ≤ row x i j :=
  sum_nonneg fun s hs => h i hi s ((mem_range.mp hs).trans_le hj)

private theorem row_mono (h : Nonnegative P x) {i j s : ℕ} (hi : i < P.m)
    (hj : j ≤ P.n) (hs : s ≤ j) : row x i s ≤ row x i j :=
  sum_le_sum_of_subset_of_nonneg (range_mono hs) fun t ht _ =>
    h i hi t ((mem_range.mp ht).trans_le hj)

private theorem slab_row (h : Nonnegative P x) {i j : ℕ}
    (hi : i < P.m) (hj : j < P.n) :
    row x i (j + 1) ≤ slab x (P.g i) (i + 1) (j + 1) := by
  apply single_le_sum (f := fun r => row x r (j + 1)) (a := i)
  · intro r hr
    exact row_nonneg h ((mem_Ico.mp hr).2.trans_le hi) hj
  · exact mem_Ico.mpr ⟨P.first i, Nat.lt_succ_self i⟩

private theorem slab_monotone (h : Nonnegative P x) {i j r s g : ℕ}
    (hi : i < P.m) (hj : j < P.n) (hr : r ≤ i) (hs : s ≤ j) :
    slab x g (r + 1) (s + 1) ≤ slab x g (i + 1) (j + 1) := by
  apply le_trans (b := slab x g (i + 1) (s + 1))
  · apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.succ_le_succ hr))
    intro t ht _
    exact row_nonneg h ((mem_Ico.mp ht).2.trans_le hi) (by omega)
  · apply sum_le_sum
    intro t ht
    exact row_mono h ((mem_Ico.mp ht).2.trans_le hi) hj (Nat.succ_le_succ hs)

private theorem slab_monge (h : Nonnegative P x) {i j r s g : ℕ}
    (hi : i < P.m) (hj : j < P.n) (hr : r < i) (hs : s < j) :
    slab x g (r + 1) (j + 1) + slab x g (i + 1) (s + 1) ≤
      slab x g (r + 1) (s + 1) + slab x g (i + 1) (j + 1) := by
  have hd : slab x g (r + 1) (j + 1) - slab x g (r + 1) (s + 1) ≤
      slab x g (i + 1) (j + 1) - slab x g (i + 1) (s + 1) := by
    unfold slab
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.succ_le_succ hr.le))
    intro t ht _
    exact sub_nonneg.mpr (row_mono h ((mem_Ico.mp ht).2.trans_le hi) hj (Nat.succ_le_succ hs.le))
  linarith only [hd]

theorem tight_regular (h : Nonnegative P x)
    (ht : ∀ i < P.m, ∀ j < P.n, slab x (P.g i) (i + 1) (j + 1) = P.cap i j) :
    Regular P := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    rw [← ht i hi j hj]
    exact (row_nonneg h hi hj).trans (slab_row h hi hj)
  · intro i hi r hg hr j hj s hs
    rw [← ht r (by omega) s (by omega), ← ht i hi j hj, P.same i hi r hg hr]
    exact slab_monotone h hi hj hr hs
  · intro i hi r hg hr j hj s hs
    rw [← ht r (by omega) j hj, ← ht i hi s (by omega), ← ht r (by omega) s (by omega),
      ← ht i hi j hj, P.same i hi r hg hr.le]
    exact slab_monge h hi hj hr hs

theorem strict_budgets (h : Nonnegative P x) (hu : Upper P x) {K : ℝ} (hk : Large P K)
    {i j : ℕ} (hi : i < P.m) (hj : j < P.n) :
    row x i (j + 1) < P.a i ∧ col x (i + 1) j < P.b j := by
  have hr (r : ℕ) (hr : r < P.m) : row x r (j + 1) ≤ K :=
    (slab_row h hr hj).trans ((hu.2.2 r hr j hj).trans (hk.2.1 r hr j hj))
  refine ⟨(hr i hi).trans_lt (hk.2.2.1 i hi), ?_⟩
  calc
    col x (i + 1) j ≤ ∑ _ ∈ range (i + 1), K := by
      apply sum_le_sum
      intro r hr'
      have hm := (mem_range.mp hr').trans_le hi
      have hb := hr r hm
      rw [row_succ] at hb
      linarith only [hb, row_nonneg h hm hj.le]
    _ = ((i + 1 : ℕ) : ℝ) * K := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ P.m * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hk.1
    _ < P.b j := hk.2.2.2 j hj

end PrefixTransport
