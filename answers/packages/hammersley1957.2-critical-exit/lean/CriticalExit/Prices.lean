module

public import CriticalExit.Law

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {V I : Type*} {g : I → Bond V} {s : Finset I} {B Y : Finset V}
    {x : V} {p t : ℝ}

lemma triangular (K : Finset V → Finset V → ℝ)
    (diag : ∀ C, K C C = 1) (above : ∀ C T, ¬ C ⊆ T → K C T = 0)
    (f : Finset V → ℝ) (P : Finset (Finset V)) :
    ∃ a : Finset V → ℝ, ∀ C ∈ P, ∑ T ∈ P, K C T * a T = f C := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · obtain ⟨A, hA, ha⟩ := P.exists_min_image card ne
      let Q := P.erase A
      have no : A ∉ Q := notMem_erase _ _
      have put : insert A Q = P := insert_erase hA
      obtain ⟨a, h⟩ := ih Q (erase_ssubset hA)
      let b := f A - ∑ T ∈ Q, K A T * a T
      let c := fun T => if T = A then b else a T
      have eq (C : Finset V) :
          ∑ T ∈ P, K C T * c T = K C A * b + ∑ T ∈ Q, K C T * a T := by
        rw [← put, sum_insert no, show c A = b by simp [c]]
        congr 1
        exact sum_congr rfl fun T ht => by simp [c, ne_of_mem_of_not_mem ht no]
      refine ⟨c, fun C hC => ?_⟩
      rw [eq]
      by_cases e : C = A
      · rw [e, diag, one_mul]
        exact sub_add_cancel _ _
      · have n : ¬ C ⊆ A := fun sub => e ((eq_iff_card_le_of_subset sub).mp (ha C hC))
        rw [above _ _ n, zero_mul, zero_add]
        exact h C (mem_erase.mpr ⟨e,hC⟩)
    · exact ⟨fun _ => 0, fun C hC => False.elim (ne ⟨C,hC⟩)⟩

theorem prices (g : I → Bond V) (s : Finset I) (p : ℝ) (B : Finset V) (f : Finset V → ℝ) :
    ∃ a : Finset V → ℝ, ∀ C ⊆ B, price (closed g s p) B a C = f C := by
  have h (C : Finset V) : cut g s C C = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    obtain ⟨_, _, _, hv, hn, _⟩ := (mem_filter.mp hi).2
    exact hn hv
  obtain ⟨a,ha⟩ := triangular (closed g s p) (fun C => by simp [closed, h])
    (fun _ _ e => by simp [closed,e]) f B.powerset
  exact ⟨a, fun _ hs => ha _ (mem_powerset.mpr hs)⟩

theorem cost (g : I → Bond V) (s : Finset I) (p : ℝ) (B : Finset V) (a : Finset V → ℝ)
    (x : V) : (∑ C ∈ B.powerset, price (closed g s p) B a C * prob p s (spans g C x)) =
      bill B a x := by
  simp only [price, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  simp_rw [mul_right_comm (closed g s p _ T) (a T)]
  rw [← sum_mul, column_cost g s p x (mem_powerset.mp hT)]
  split <;> simp_all

theorem exact_cost (g : I → Bond V) (s : Finset I) (p : ℝ) (B : Finset V) (f : Finset V → ℝ) :
    ∃ a : Finset V → ℝ, (∀ C ⊆ B, price (closed g s p) B a C = f C) ∧
      ∀ x : V, bill B a x = ∑ C ∈ B.powerset, f C * prob p s (spans g C x) := by
  obtain ⟨a,ha⟩ := prices g s p B f
  refine ⟨a, ha, fun x => ?_⟩
  rw [← cost g s p]
  exact sum_congr rfl fun C hc => by rw [ha C (mem_powerset.mp hc)]

theorem majorant (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    exits g s p B Y x ≤ t ↔ ∃ a : Finset V → ℝ, bill B a x ≤ t ∧
      ∀ C ⊆ B, demand (closed g s p) B Y C ≤ price (closed g s p) B a C := by
  rw [exit_formula g s p hx hd]
  constructor
  · intro h
    obtain ⟨a,hf,hb⟩ := exact_cost g s p B (demand (closed g s p) B Y)
    exact ⟨a, (hb x).le.trans h, fun C hc => (hf C hc).ge⟩
  · rintro ⟨a,hb,hf⟩
    rw [← cost g s p] at hb
    exact le_trans (sum_le_sum fun C hc => mul_le_mul_of_nonneg_right
      (hf C (mem_powerset.mp hc)) (prob_nonneg hp s _)) hb

theorem minorant (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    t < exits g s p B Y x ↔ ∃ a : Finset V → ℝ, t < bill B a x ∧
      ∀ C ⊆ B, price (closed g s p) B a C ≤ demand (closed g s p) B Y C := by
  rw [exit_formula g s p hx hd]
  constructor
  · intro h
    obtain ⟨a,hf,hb⟩ := exact_cost g s p B (demand (closed g s p) B Y)
    exact ⟨a, h.trans_le (hb x).ge, fun C hc => (hf C hc).le⟩
  · rintro ⟨a,hb,hf⟩
    rw [← cost g s p] at hb
    exact lt_of_lt_of_le hb (sum_le_sum fun C hc => mul_le_mul_of_nonneg_right
      (hf C (mem_powerset.mp hc)) (prob_nonneg hp s _))

theorem confined (g : I → Bond V) (s : Finset I) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ B) (hd : Disjoint B Y) :
    t < miss g s p B Y x ↔ ∃ a : Finset V → ℝ, t < bill B a x ∧
      ∀ C ⊆ B, price (closed g s p) B a C ≤ closed g s p C (B ∪ Y) := by
  rw [miss_formula g s p hx hd]
  constructor
  · intro h
    obtain ⟨a,hf,hb⟩ := exact_cost g s p B (fun C => closed g s p C (B ∪ Y))
    exact ⟨a, h.trans_le (hb x).ge, fun C hc => (hf C hc).le⟩
  · rintro ⟨a,hb,hf⟩
    rw [← cost g s p] at hb
    exact lt_of_lt_of_le hb (sum_le_sum fun C hc => mul_le_mul_of_nonneg_right
      (hf C (mem_powerset.mp hc)) (prob_nonneg hp s _))

end CriticalExit
