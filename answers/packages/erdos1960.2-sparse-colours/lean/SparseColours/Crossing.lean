module

public import SparseColours.SimpleTest

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {m L : ℕ} (q : ℕ) [NeZero q]

lemma last_le (x : Graph V) (ω : Fin m → Pair V) : x ≤ lastGraph x ω := by
  rw [last_list]
  exact Multiset.le_add_left _ _

lemma all_good (r : ℕ) (x : Graph V) (ω : Fin m → Pair V)
    (h : opt q (lastGraph x ω) ≤ r) :
    total (feasible q r) x ω = (m:ℝ)+1 := by
  induction m generalizing x with
  | zero =>
    change opt q x ≤ r at h
    simp [total,history,feasible,h]
  | succ m ih =>
    have hh := (opt_mono q (last_le x ω)).trans h
    rw [last_succ] at h
    rw [total_succ,ih _ _ h,feasible,ite_eq_left hh,Nat.cast_succ]
    ring

lemma failure_le (r : ℕ) (x : Graph V) (ω : Fin m → Pair V)
    (h : r < opt q (lastGraph x ω)) : total (feasible q r) x ω ≤ (m:ℝ) := by
  induction m generalizing x with
  | zero =>
    change r < opt q x at h
    simp [total,history,feasible,h.not_ge]
  | succ m ih =>
    rw [last_succ] at h
    rw [total_succ,Nat.cast_succ,add_comm (m:ℝ)]
    refine add_le_add ?_ (ih _ _ h)
    unfold feasible
    split <;> norm_num

lemma failure_flag (r : ℕ) (h : m ≤ L) (ω : Fin L → Pair V) :
    (if total (feasible q r) 0 ω ≤ m then (1:ℝ) else 0) =
      1 - feasible q r (lastGraph 0 (first h ω)) := by
  have hh := cap_total (feasible_anti q r) (feasible_nonneg q r) h 0 ω
  by_cases hx : opt q (lastGraph 0 (first h ω)) ≤ r
  · have ht := (all_good q r 0 (first h ω) hx).symm.le.trans hh.1
    have ht' : ¬ total (feasible q r) 0 ω ≤ (m:ℝ) := by linarith only [ht]
    simp only [ite_eq_right ht',feasible,ite_eq_left hx,sub_self]
  · have he : feasible q r (lastGraph 0 (first h ω)) = 0 := by simp [feasible,hx]
    have ht := hh.2
    rw [he,mul_zero,add_zero] at ht
    rw [he,sub_zero,ite_eq_left (ht.trans (failure_le q r _ _ (lt_of_not_ge hx)))]

lemma failure_formula (r : ℕ) (h : m ≤ lengthAll V) :
    failureProb V q r m = 1 - survivesAt V q r m := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  unfold failureProb
  simp only [failure_flag q r h,avg_sub,avg_const]
  exact congrArg (fun x : ℝ => 1-x)
    (avg_initial h le_rfl (fun ω => feasible q r (lastGraph 0 ω.val)))

lemma empty_good (V : Type) [Fintype V] (r : ℕ) : failureProb V q r 0 = 0 := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) (Nat.zero_le _))
  rw [failure_formula q r (Nat.zero_le _)]
  have hv : opt q (0 : Graph V) ≤ r := (opt_le q 0 (fun _ => 0)).trans (by simp [cost])
  simp [survivesAt,lastGraph,history,feasible,hv]

theorem simple_atom (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 4 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r m : ℕ, m ≤ Γ * Fintype.card V →
      m < (Fintype.card V).choose 2 →
      failureProb V q r (m+1) - failureProb V q r m ≤ C / Real.sqrt (Fintype.card V) := by
  have hp : 0 < penalty Γ := Real.exp_pos _
  refine ⟨penalty Γ * Real.exp (4*Γ) * 6,by positivity,?_⟩
  intro V _ hn q _ hq r m h hm
  rw [failure_formula q r (Nat.succ_le_of_lt hm),failure_formula q r hm.le]
  linarith only [survive_difference hn hq r h hm]

lemma failure_mono (V : Type) [Fintype V] (r : ℕ) : Monotone (failureProb V q r) := by
  intro m n hmn
  have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
  apply avg_le
  intro ω
  split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

end SparseColours.Occ
