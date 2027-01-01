module

public import Pendant.Incidence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

lemma by_edge (r : ℕ) (F : Finset V → V → V → ℝ) :
    (∑ A ∈ layer V r, ∑ y ∈ Aᶜ, ∑ x ∈ A, F A x y) =
      ∑ x, ∑ y, ∑ A ∈ (layer V r).filter (fun A => x ∈ A ∧ y ∉ A), F A x y := by
  have h (A : Finset V) : (∑ y ∈ Aᶜ, ∑ x ∈ A, F A x y) =
      ∑ x, ∑ y, if x ∈ A ∧ y ∉ A then F A x y else 0 := by
    rw [sum_comm]
    have hy (x : V) : (∑ y ∈ Aᶜ, F A x y) = ∑ y, if y ∈ Aᶜ then F A x y else 0 :=
      (Fintype.sum_ite_mem _ _).symm
    rw [← Fintype.sum_ite_mem A]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ A <;> simp only [hx,hy,mem_compl,true_and,false_and,↓reduceIte,sum_const_zero]
  simp_rw [h,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Energy entering the vacancy v from a configuration A. -/
def incoming (G : SimpleGraph V) (f : Finset V → ℝ) (A : Finset V) (v : V) :=
  ∑ w ∈ A, if G.Adj w v then (f A - f (insert v (A.erase w)))^2 else 0

def flow (G : SimpleGraph V) (f : Finset V → ℝ) (A : Finset V) :=
  ∑ v ∈ Aᶜ, incoming G f A v

omit [Fintype V] in
lemma incoming_nonneg (G : SimpleGraph V) (f : Finset V → ℝ) (A : Finset V) (v : V) :
    0 ≤ incoming G f A v := by
  apply sum_nonneg
  intro w _
  split
  · exact sq_nonneg _
  · exact le_rfl

omit [Fintype V] in
lemma incoming_ge (G : SimpleGraph V) (f : Finset V → ℝ) (A : Finset V) {v w : V}
    (hw : w ∈ A) (he : G.Adj w v) : (f A - f (insert v (A.erase w)))^2 ≤ incoming G f A v := by
  unfold incoming
  have h := single_le_sum (s := A) (f := fun w =>
    if G.Adj w v then (f A - f (insert v (A.erase w)))^2 else (0:ℝ))
    (fun w _ => by split <;> positivity) hw
  rwa [ite_eq_left he] at h

lemma total_flow (G : SimpleGraph V) (r : ℕ) (f : Finset V → ℝ) :
    (∑ A ∈ layer V r, flow G f A) = 2 * exclusionEnergy G r f := by
  unfold flow incoming exclusionEnergy
  rw [by_edge,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : G.Adj i j <;> simp [hij,moveEnergy]

lemma marked_incidence (k : ℕ) (F : Finset V → ℝ) :
    (∑ B ∈ layer V k, ∑ x ∈ Bᶜ, F (insert x B)) =
      ((k:ℝ)+1) * ∑ A ∈ layer V (k+1), F A := by
  rw [mark_sum k (fun B x => F (insert x B)),mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [sum_congr (g := fun _ => F A) rfl (fun x hx => by rw [insert_erase hx]),
    sum_const,nsmul_eq_mul,mem_layer.mp hA,Nat.cast_add,Nat.cast_one]

lemma vacant_reversal (r : ℕ) (I : Finset V → V → ℝ) :
    (∑ A ∈ layer V r, ∑ y ∈ Aᶜ, ∑ z ∈ A, I (insert y (A.erase z)) z) =
      (r:ℝ) * ∑ A ∈ layer V r, ∑ z ∈ Aᶜ, I A z := by
  have h : (∑ A ∈ layer V r, ∑ y ∈ Aᶜ, ∑ z ∈ A, I (insert y (A.erase z)) z) =
      ∑ A ∈ layer V r, ∑ z ∈ Aᶜ, ∑ _ ∈ A, I A z := by
    rw [by_edge, by_edge, sum_comm]
    apply sum_congr rfl
    intro y _
    exact sum_congr rfl fun z _ => reverse_sum r (fun A => I A z) z y
  rw [h,mul_sum]
  apply sum_congr rfl
  intro A hA
  simp only [sum_const,nsmul_eq_mul,mem_layer.mp hA,mul_sum]

/-- Directed energy when both endpoints are outside B. -/
def availableFlow (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) :=
  ∑ x ∈ Bᶜ, ∑ y ∈ Bᶜ, if G.Adj x y then (f (insert x B) - f (insert y B))^2 else 0

lemma available_sum (G : SimpleGraph V) (k : ℕ) (f : Finset V → ℝ) :
    (∑ B ∈ layer V k, availableFlow G f B) = 2 * exclusionEnergy G (k+1) f := by
  unfold availableFlow
  rw [mark_sum,← total_flow]
  apply sum_congr rfl
  intro A _
  rw [flow]
  unfold incoming
  rw [sum_comm (s := Aᶜ)]
  apply sum_congr rfl
  intro x hx
  have hcompl : (A.erase x)ᶜ = insert x Aᶜ := by
    ext i
    by_cases hi : i = x <;> simp [hi]
  rw [hcompl,sum_insert (by simpa using hx),insert_erase hx]
  simp

private lemma exchange_outside (B : Finset V) (F : V → V → ℝ) :
    (∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, F y x) =
       ∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, F x y := by
  have hs (x : V) : (insert x B)ᶜ = Bᶜ.filter (fun y => y ≠ x) := by
    ext y
    simp [and_comm]
  simp_rw [hs,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [ne_comm]

def pairCost (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) (x y : V) :=
  let A := insert x B
  incoming G f A y + incoming G f (insert y B) x +
    (B.card:ℝ) * ∑ z ∈ A, incoming G f (insert y (A.erase z)) z

omit [Fintype V] in
lemma pairCost_nonneg (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) (x y : V) :
    0 ≤ pairCost G f B x y :=
  add_nonneg (add_nonneg (incoming_nonneg ..) (incoming_nonneg ..))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => incoming_nonneg ..))

lemma pairCost_sum (G : SimpleGraph V) (k : ℕ) (f : Finset V → ℝ) :
    (∑ B ∈ layer V k, ∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y) =
    (2*((k:ℝ)+1)+k*(k+1)^2) * (2 * exclusionEnergy G (k+1) f) := by
  let J := fun A : Finset V => ∑ y ∈ Aᶜ, ∑ z ∈ A, incoming G f (insert y (A.erase z)) z
  have split (B : Finset V) (hB : B ∈ layer V k) :
      (∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y) =
        (∑ x ∈ Bᶜ, flow G f (insert x B)) + (∑ x ∈ Bᶜ, flow G f (insert x B)) +
          k*(∑ x ∈ Bᶜ, J (insert x B)) := by
    simp only [pairCost,mem_layer.mp hB,sum_add_distrib,← mul_sum]
    rw [exchange_outside B (fun y x => incoming G f (insert y B) x)]
    rfl
  have hJ : (∑ A ∈ layer V (k+1), J A) = ((k:ℝ)+1) * (2 * exclusionEnergy G (k+1) f) := by
    rw [← total_flow]
    simpa only [Nat.cast_add,Nat.cast_one,J,flow] using vacant_reversal (k+1) (incoming G f)
  rw [sum_congr rfl split,sum_add_distrib,sum_add_distrib,← mul_sum,
    marked_incidence k (flow G f),marked_incidence k J,total_flow,hJ]
  ring

end Pendant
