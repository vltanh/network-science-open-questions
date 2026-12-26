module

public import Checkerboards.Stability

public section

namespace Checkerboards

open Finset
variable {n : ℕ} {M : Board n n} {i j a b u v : Fin n}

private abbrev bad (M : Board n n) := mixed (offDiag n) M (n-2)

private theorem rev (p : bad M i j) : bad M j i := by
  unfold bad mixed at *
  rwa [diff_symm]

private theorem constant (h : ¬bad M i j) (ia : i ≠ a) (ja : j ≠ a)
    (ib : i ≠ b) (jb : j ≠ b) :
    M i a = M j a ↔ M i b = M j b := by
  by_cases ij : i = j
  · simp [ij]
  unfold bad mixed at h
  rw [diff_card] at h
  let t := (common (offDiag n) i j).filter fun c ↦ M i c ≠ M j c
  have ma : a ∈ common (offDiag n) i j := by simp [offDiag,ia,ja]
  have mb : b ∈ common (offDiag n) i j := by simp [offDiag,ib,jb]
  by_cases e : t.Nonempty
  · have bound : n-2 ≤ t.card := Nat.le_of_not_lt fun lt ↦ h ⟨card_pos.mpr e,lt⟩
    have eq : t = common (offDiag n) i j :=
      eq_of_subset_of_card_le (filter_subset ..) ((off_size i j ij).le.trans bound)
    exact iff_of_false (mem_filter.mp (show a ∈ t by rwa [eq])).2
      (mem_filter.mp (show b ∈ t by rwa [eq])).2
  exact iff_of_true (by by_contra ne; exact e ⟨a,mem_filter.mpr ⟨ma,ne⟩⟩)
    (by by_contra ne; exact e ⟨b,mem_filter.mpr ⟨mb,ne⟩⟩)

private theorem compose {x y z r s t : Bool} (l : x = z ↔ r = t)
    (h : y = z ↔ s = t) : x = y ↔ r = s := by
  revert l h
  cases x <;> cases y <;> cases z <;> cases r <;> cases s <;> cases t <;> decide

/-- Two rows that agree up to complementation with both ends of a mixed
pair would make the pair uniform on all common columns. -/
private theorem no_two (hn : 5 ≤ n) (p : bad M i j)
    (iu : ¬bad M i u) (ju : ¬bad M j u) (iv : ¬bad M i v) (jv : ¬bad M j v) :
    u = v := by
  by_contra uv
  have small : ({i,j,u,v} : Finset (Fin n)).card < univ.card (α:=Fin n) := by
    have := card_insert_le i ({j,u,v} : Finset (Fin n))
    have := card_insert_le j ({u,v} : Finset (Fin n))
    have := card_insert_le u ({v} : Finset (Fin n))
    rw [card_fin]
    have := card_singleton v
    omega
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton] at hc
  have ic : i ≠ c := fun e ↦ hc (.inl e.symm)
  have jc : j ≠ c := fun e ↦ hc (.inr (.inl e.symm))
  have uc : u ≠ c := fun e ↦ hc (.inr (.inr (.inl e.symm)))
  have vc : v ≠ c := fun e ↦ hc (.inr (.inr (.inr e.symm)))
  have all : ∀ k ∈ common (offDiag n) i j, M i k = M j k ↔ M i c = M j c := by
    intro k hk
    simp [offDiag] at hk
    by_cases uk : u = k
    · have vk : v ≠ k := fun e ↦ uv (uk.trans e.symm)
      exact compose (constant iv hk.1 vk ic vc) (constant jv hk.2 vk jc vc)
    exact compose (constant iu hk.1 uk ic uc) (constant ju hk.2 uk jc uc)
  have ne : i ≠ j := by
    rintro rfl
    have := p.1
    simp at this
  unfold bad mixed at p
  rw [diff_card,card_filter] at p
  by_cases eq : M i c = M j c
  · have z : ∀ k ∈ common (offDiag n) i j, (if M i k ≠ M j k then 1 else 0) = 0 :=
      fun k hk ↦ by simp [(all k hk).mpr eq]
    rw [sum_const_nat z] at p
    omega
  have o : ∀ k ∈ common (offDiag n) i j, (if M i k ≠ M j k then 1 else 0) = 1 :=
    fun k hk ↦ by simp [all k hk,eq]
  rw [sum_const_nat o,off_size i j ne] at p
  omega

private noncomputable def mark (M : Board n n) (i j : Fin n) : ℕ := by
  classical
  exact if bad M i j then 1 else 0

private theorem marked (p : bad M i j) : mark M i j = 1 := by
  classical
  simp [mark,p]

private theorem mark_symm (M : Board n n) (i j : Fin n) : mark M i j = mark M j i := by
  classical
  simp only [mark,show bad M i j ↔ bad M j i from ⟨rev,rev⟩]

@[simp] private theorem unmarked (M : Board n n) (i : Fin n) : mark M i i = 0 := by
  simp [mark,bad,mixed]

private theorem cover (hn : 5 ≤ n) (p : bad M i j) :
    n-1 ≤ (∑ k, mark M i k) + (∑ k, mark M j k) := by
  classical
  let gap := univ.filter fun k ↦ ¬bad M i k ∧ ¬bad M j k
  have few : gap.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,ia,ja⟩ := mem_filter.mp ha
    obtain ⟨_,ib,jb⟩ := mem_filter.mp hb
    exact no_two hn p ia ja ib jb
  have h : n ≤ (∑ k, mark M i k) + (∑ k, mark M j k) + gap.card := by
    unfold gap
    rw [card_filter,←sum_add_distrib,←sum_add_distrib]
    have bound : (∑ _ : Fin n, 1) = n := by simp
    refine bound.ge.trans ?_
    refine sum_le_sum fun k _ ↦ ?_
    by_cases a : bad M i k <;> by_cases b : bad M j k <;> simp [a,b,mark]
  omega

private theorem many (hn : 5 ≤ n) (p : bad M i j) :
    2*(n-2) ≤ ∑ u, ∑ v, mark M u v := by
  have ne : i ≠ j := by
    rintro rfl
    have := p.1
    simp at this
  let rest := (univ.erase i).erase j
  have dec (f : Fin n → ℕ) : (∑ k, f k) = f i + (f j + ∑ k ∈ rest, f k) := by
    unfold rest
    rw [add_sum_erase _ f (show j ∈ univ.erase i by simp [ne.symm]),
      add_sum_erase _ f (mem_univ _)]
  have rows := cover hn p
  rw [dec (mark M i),dec (mark M j),unmarked,unmarked,marked p,marked (rev p)] at rows
  have extra : (∑ v ∈ rest, mark M i v) + (∑ v ∈ rest, mark M j v) ≤
      ∑ u ∈ rest, ∑ v, mark M u v := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun u _ ↦ ?_
    rw [dec (mark M u),mark_symm M i u,mark_symm M j u]
    omega
  rw [dec (fun u ↦ ∑ v, mark M u v)]
  have := cover hn p
  omega

theorem loopless_gap (M : Board n n) (hn : 5 ≤ n)
    (bad : ∃ i j, mixed (offDiag n) M (n-2) i j) :
    4*(n-2)*count (offDiag n) M + (n-2)*(n-3)^2 ≤
      4*n*halfProduct (n-1)*halfProduct (n-2) := by
  obtain ⟨i,j,h⟩ := bad
  let d := differences (offDiag n) M
  have bound : ∀ u v, (n-3)*mark M u v ≤ d u v * (n-2-d u v) := by
    intro u v
    by_cases p : 0 < d u v ∧ d u v < n-2
    · rw [marked p,mul_one]
      exact (show n-3 ≤ n-2-1 by omega).trans (interior p.1 p.2)
    have z : mark M u v = 0 := by
      unfold mark
      split
      next k => exact (p k).elim
      rfl
    simp [z]
  have sum : (n-3)*(∑ u, ∑ v, mark M u v) ≤ 2*defect (offDiag n) M (n-2) := by
    unfold defect
    rw [twice _ (by simp) (by intro u v; rw [diff_symm _ _ u v])]
    simp only [mul_sum]
    exact sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ bound u v
  have lower : (n-3)*(n-2) ≤ defect (offDiag n) M (n-2) := by
    have t := (Nat.mul_le_mul_left _ (many hn h)).trans sum
    nlinarith
  have hi := masked (M:=M) (G:=offDiag n) (q:=n-2) (fun _ _ ne ↦ (off_size _ _ ne).le)
  rw [show n-2-1=n-3 by omega] at hi
  have hi' := margin_bound (M:=M) (G:=offDiag n) (n-1) (fun c ↦ (off_column c).le)
  nlinarith only [hi,Nat.mul_le_mul_left (n-3) lower,
    Nat.mul_le_mul_left (4*halfProduct (n-2)) hi']

end Checkerboards
