module

public import Checkerboards.Counting

public section

namespace Checkerboards
open Finset

variable {m n q : ℕ} {G M : Board m n}
  {i j : Fin m} {k : Fin n}

@[expose] def Colorable (G M : Board m n) (r : Fin m → Bool) :=
  ∀ i j, ∀ k ∈ common G i j, M i k = M j k ↔ r i = r j

def divide (r : Fin m → Bool) :=
  (univ.filter fun i ↦ r i = true).card * (univ.filter fun i ↦ r i = false).card

private def cut (r : Fin m → Bool) (q : ℕ) (i j : Fin m) :=
  if r i = r j then 0 else halfProduct q

theorem divide_le (r : Fin m → Bool) : divide r ≤ halfProduct m := by
  apply max_product
  rw [card_filter,card_filter,←sum_add_distrib]
  rw [sum_const_nat (m:=1) (by intro i _; cases r i <;> decide),card_fin,mul_one]

private theorem cut_sum (r : Fin m → Bool) (q : ℕ) :
    pairs (cut r q) = divide r * halfProduct q := by
  have h := twice (cut r q) (by simp [cut]) (by intro i j; simp [cut,eq_comm])
  have split : ∀ i j, cut r q i j =
      ((if r i = true ∧ r j = false then 1 else 0) +
       (if r i = false ∧ r j = true then 1 else 0)) * halfProduct q := by
    intro i j
    unfold cut
    cases r i <;> cases r j <;> simp
  conv_rhs at h => simp only [split,←sum_mul,sum_add_distrib]
  rw [cross,cross,mul_comm (univ.filter fun i ↦ r i = false).card] at h
  unfold divide
  rw [add_mul] at h
  omega

theorem split_count (s : Split G M q) :
    count G M = halfProduct m * halfProduct q := by
  obtain ⟨r,p,h⟩ := s
  have eq : weight G M = cut r q := by
    funext i j
    unfold cut
    split
    next eq =>
      have z : forward G M i j = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨g,a,b⟩ := mem_filter.mp hk
        have := ((h i j).1 k g).mpr eq
        simp [a,b] at this
      simp [weight,z]
    next ne => exact (h i j).2 ne
  unfold count
  rw [eq,cut_sum,show divide r = halfProduct m from p]

private theorem zero_test (capacity : ∀ i j, i ≠ j → (common G i j).card = q)
    (clean : ¬ ∃ i j, mixed G M q i j) (h : k ∈ common G i j) :
    differences G M i j = 0 ↔ M i k = M j k := by
  constructor
  · intro z
    rw [diff_card,card_eq_zero] at z
    by_contra bad
    have : k ∈ (common G i j).filter fun c ↦ M i c ≠ M j c := mem_filter.mpr ⟨h,bad⟩
    simp [z] at this
  intro eq
  by_cases ij : i = j
  · simp [ij]
  have small : differences G M i j < q := by
    rw [diff_card,←capacity i j ij]
    apply card_lt_card
    exact ⟨filter_subset ..,fun sub ↦ (mem_filter.mp (sub h)).2 eq⟩
  exact Nat.eq_zero_of_not_pos fun hp ↦ clean ⟨i,j,hp,small⟩

theorem coloring (hm : 0 < m) (capacity : ∀ i j, i ≠ j → (common G i j).card = q)
    (triple : ∀ i j l, ∃ c, G i c = true ∧ G j c = true ∧ G l c = true)
    (clean : ¬ ∃ i j, mixed G M q i j) : ∃ r, Colorable G M r := by
  let p : Fin m := ⟨0,hm⟩
  let r := fun i ↦ decide (differences G M i p = 0)
  refine ⟨r,fun i j k hk ↦ ?_⟩
  obtain ⟨c,ci,cj,cp⟩ := triple i j p
  have h₁ := zero_test capacity clean (mem_common.mpr ⟨ci,cp⟩)
  have h₂ := zero_test capacity clean (mem_common.mpr ⟨cj,cp⟩)
  have h₃ := zero_test capacity clean (mem_common.mpr ⟨ci,cj⟩)
  rw [←zero_test capacity clean hk,h₃]
  simp only [r,decide_eq_decide,h₁,h₂]
  cases M i c <;> cases M j c <;> cases M p c <;> decide

theorem color_bound {r : Fin m → Bool} (cap : ∀ i j, i ≠ j → (common G i j).card ≤ q)
    (co : Colorable G M r) (hq : 2 ≤ q) :
    count G M ≤ halfProduct m * halfProduct q ∧
      (count G M = halfProduct m * halfProduct q → Split G M q) := by
  have le : ∀ i j, weight G M i j ≤ cut r q i j := by
    intro i j
    unfold cut
    split
    next eq =>
      have z : forward G M i j = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro c hc
        obtain ⟨g,a,b⟩ := mem_filter.mp hc
        have := (co i j c g).mpr eq
        simp [a,b] at this
      simp [weight,z]
    next ne => exact weight_le _ _ (cap i j (fun e ↦ ne (e ▸ rfl)))
  have rel : 2 * count G M ≤ 2 * (divide r * halfProduct q) := by
    rw [count_twice,←cut_sum,twice _ (by simp [cut]) (by intro i j; simp [cut,eq_comm])]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ le i j
  have ub := Nat.mul_le_mul_right (halfProduct q) (divide_le r)
  refine ⟨by omega,?_⟩
  intro top
  have eq : divide r * halfProduct q = halfProduct m * halfProduct q := by omega
  have side : divide r = halfProduct m := Nat.eq_of_mul_eq_mul_right (half_pos hq) eq
  have all : (∑ i, ∑ j, weight G M i j) = ∑ i, ∑ j, cut r q i j := by
    rw [←count_twice,←twice (cut r q) (by simp [cut]) (by intro i j; simp [cut,eq_comm]),
      cut_sum,eq,top]
  refine ⟨r,side,fun i j ↦ ⟨co i j,fun ne ↦ ?_⟩⟩
  have row := (sum_eq_sum_iff_of_le (s:=univ)
    (fun i _ ↦ sum_le_sum (s:=univ) (fun j _ ↦ le i j))).mp all i (mem_univ _)
  have entry := (sum_eq_sum_iff_of_le (fun j _ ↦ le i j)).mp row j (mem_univ _)
  simpa [cut,ne] using entry

theorem rectangle_equality (M : Board m n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    count (allCells m n) M = halfProduct m * halfProduct n ↔
      Split (allCells m n) M n := by
  refine ⟨fun e ↦ ?_,split_count⟩
  have clean : ¬ ∃ i j, mixed (allCells m n) M n i j := by
    rintro ⟨i,j,a,b⟩
    have z : defect (allCells m n) M n = 0 := by
      have h := all_bound M
      rw [e] at h
      have l : 1 ≤ n-1 := by omega
      nlinarith
    have t := twice (m:=m)
      (fun i j ↦ differences (allCells m n) M i j * (n - differences (allCells m n) M i j))
      (by simp) (by intro u v; rw [diff_symm _ _ u v])
    unfold defect at z
    rw [z, mul_zero] at t
    have le := single_le_sum (s:=univ) (f:=fun i ↦ ∑ j,
      differences (allCells m n) M i j * (n - differences (allCells m n) M i j))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have le' := single_le_sum (s:=univ) (f:=fun j ↦
      differences (allCells m n) M i j * (n - differences (allCells m n) M i j))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    exact (Nat.not_lt_of_ge ((le'.trans le).trans t.symm.le)) (Nat.mul_pos a (by omega))
  obtain ⟨r,co⟩ := coloring (G:=allCells m n) (M:=M) (q:=n) (by omega) (by simp)
    (fun _ _ _ ↦ ⟨⟨0,by omega⟩,rfl,rfl,rfl⟩) clean
  exact (color_bound (by simp) co hn).2 e

end Checkerboards
