module

public import LastCycles.CatalanCut

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}

variable [Fintype A] {q : A → ℕ}

/-- Sufficient reserve to continue to a graph of minimum degree two. -/
def full (E : Finset (A × A)) (q : A → ℕ) := ∀ v, 2 ≤ q v + loadAt E v

def minimal (E : Finset (A × A)) (q : A → ℕ) := ∀ v, q v + loadAt E v = 2

omit [Fintype A] in
lemma full.bonus (h : full E q) (v : A) : full E (raise q v) :=
  fun u => (h u).trans (Nat.add_le_add_right (raise_le _ _ _) _)

omit [Fintype A] in
lemma full.strict (h : full E q) (v : A) : ¬minimal E (raise q v) := by
  intro he
  have hh := he v
  rw [raise,ite_eq_left rfl] at hh
  have := h v
  omega

omit [Fintype A] in
lemma full.delete (h : full E q) (he : e ∈ E) : full (E.erase e) (reserve q e) := by
  intro u
  rw [reserve_load he]
  exact h u

omit [Fintype A] in
lemma minimal_delete (he : e ∈ E) :
    minimal (E.erase e) (reserve q e) ↔ minimal E q := by
  simp only [minimal,reserve_load he]

lemma loads_sum (E : Finset (A × A)) : ∑ v, loadAt E v = 2*#E := by
  unfold loadAt
  rw [sum_comm]
  have h (e : A × A) (_ : e ∈ E) :
      (∑ v : A, ((if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0))) = 2 := by
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
    simp
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]

lemma charge_sum (q : A → ℕ) :
    ∑ v : A, (if 0 < q v then 1 else 0) = #(charged q) := by
  rw [← sum_filter,charged,sum_const,smul_eq_mul,mul_one]

lemma ends_sum (E : Finset (A × A)) :
    ∑ v : A, (if v ∈ ends E then 1 else 0) = #(ends E) := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]

lemma Forest.charge_lower (f : Forest E a b) (h : full E q) :
    Fintype.card A + b ≤ #(charged q) + #E := by
  have hs (v : A) (_ : v ∈ univ) :
      1 + (if v ∈ ends E then 1 else 0) ≤
        (if 0 < q v then 1 else 0) + loadAt E v := by
    have := h v
    by_cases he : v ∈ ends E
    · rw [ite_eq_left he]
      have := load_pos he
      split <;> omega
    rw [ite_eq_right he]
    have := load_zero he
    split <;> omega
  have hh := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    ends_sum,charge_sum,loads_sum,f.sizes] at hh
  omega

lemma Forest.charge_eq (f : Forest E a b) (h : minimal E q) :
    Fintype.card A + b = #(charged q) + #E := by
  have hs (v : A) (_ : v ∈ univ) :
      1 + (if v ∈ ends E then 1 else 0) =
        (if 0 < q v then 1 else 0) + loadAt E v := by
    have := h v
    by_cases he : v ∈ ends E
    · rw [ite_eq_left he]
      have := load_pos he
      split <;> omega
    rw [ite_eq_right he]
    have := load_zero he
    split <;> omega
  have hh := sum_congr rfl hs
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    ends_sum,charge_sum,loads_sum,f.sizes] at hh
  omega

end LastCycles
