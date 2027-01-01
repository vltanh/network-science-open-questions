module

public import ReceiverTest.ProfileValue
public import ReceiverTest.Network
public import ReceiverTest.Transport

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ}

def excess (x : ℝ) := x*(x-1)

lemma excess_nonneg {x : ℝ} (h : x = 0 ∨ 1 ≤ x) : 0 ≤ excess x := by
  rcases h with rfl|h
  · simp [excess]
  exact mul_nonneg (by linarith) (by linarith)

lemma excess_sq (x : ℝ) : x^2 ≤ 2*excess x + 1 := by
  unfold excess
  nlinarith [sq_nonneg (x-1)]

lemma split_excess (A : Digraph n) :
    incidenceExcess A =
      (∑ i, excess (out A i)) + (∑ i, excess (incoming A i)) +
        2*(∑ i, out A i*incoming A i) := by
  rw [incidenceExcess,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [sum_add_distrib,excess,out,incoming]
  ring

lemma sq_sum (u : Fin n → ℝ) :
    (∑ i, u i^2) = (∑ i, u i) + ∑ i, excess (u i) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold excess;ring

lemma sq_out_lower (A : Digraph n) : arcCount A ≤ ∑ i, out A i^2 := by
  rw [sq_sum]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => excess_nonneg (out_integral A i))

lemma sq_in_lower (A : Digraph n) : arcCount A ≤ ∑ i, incoming A i^2 := by
  rw [sq_sum,sum_incoming]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => excess_nonneg (in_integral A i))

lemma incidence_bounds (A : Digraph n) :
    (∑ i, excess (out A i)) ≤ incidenceExcess A ∧
    (∑ i, excess (incoming A i)) ≤ incidenceExcess A ∧
    (∑ i, out A i*incoming A i) ≤ incidenceExcess A := by
  have h₁ := sum_nonneg (s := univ) fun i _ => excess_nonneg (out_integral A i)
  have h₂ := sum_nonneg (s := univ) fun i _ => excess_nonneg (in_integral A i)
  have h₃ := sum_nonneg (s := univ) fun i _ => mul_nonneg (out_nonneg A i) (in_nonneg A i)
  rw [split_excess]
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Margins for the product fit, with a common bound on diagonal leakage and
the excess over the second moment of a matching. -/
structure Plan (n : ℕ) where
  u : Fin n → ℝ
  v : Fin n → ℝ
  T : ℝ
  η : ℝ
  pos : 0 < T
  ep : 0 < η
  small : η ≤ 1/1000
  large : 1 ≤ η*T
  un : ∀ i, 0 ≤ u i
  vn : ∀ i, 0 ≤ v i
  su : ∑ i, u i = T
  sv : ∑ i, v i = T
  au : ∑ i, u i^2 ≤ (1+η)*T
  av : ∑ i, v i^2 ≤ (1+η)*T
  cu : ∀ i, u i^2 ≤ 3*η*T
  cv : ∀ i, v i^2 ≤ 3*η*T
  overlap : ∑ i, u i*v i ≤ η*T

structure Thin (A : Digraph n) (η : ℝ) : Prop where
  ep : 0 < η
  small : η ≤ 1/1000
  large : 1 ≤ η*arcCount A
  sparse : arcCount A ≤ η*n
  empty : mutualCount A = 0
  bound : incidenceExcess A ≤ η*arcCount A

namespace Thin

variable {A : Digraph n} {η : ℝ} (h : Thin A η)
include h

lemma pos : 0 < arcCount A :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.large) h.ep.le

lemma npos : 0 < (n:ℝ) :=
  pos_of_mul_pos_right (h.pos.trans_le h.sparse) h.ep.le

lemma hn : 0 < n := by exact_mod_cast h.npos

def full : Plan n where
  u := out A
  v := incoming A
  T := arcCount A
  η := η
  pos := h.pos
  ep := h.ep
  small := h.small
  large := h.large
  un := out_nonneg A
  vn := in_nonneg A
  su := rfl
  sv := sum_incoming A
  au := by
    rw [sq_sum,show (∑ i, out A i) = arcCount A by rfl]
    linarith [(incidence_bounds A).1,h.bound]
  av := by
    rw [sq_sum,sum_incoming]
    linarith [(incidence_bounds A).2.1,h.bound]
  cu i := by
    have hi := single_le_sum (s := univ)
      (fun j _ => excess_nonneg (out_integral A j)) (mem_univ i)
    linarith [h.large,h.bound,(incidence_bounds A).1,excess_sq (out A i)]
  cv i := by
    have hi := single_le_sum (s := univ)
      (fun j _ => excess_nonneg (in_integral A j)) (mem_univ i)
    linarith [h.large,h.bound,(incidence_bounds A).2.1,excess_sq (incoming A i)]
  overlap := (incidence_bounds A).2.2.trans h.bound

lemma uniform_small : arcCount A / n ≤ η := (div_le_iff₀ h.npos).mpr h.sparse

lemma uniform_sq : (∑ _i : Fin n, (arcCount A / n)^2) ≤ η * arcCount A := by
  have ht := mul_le_mul_of_nonneg_right h.uniform_small h.pos.le
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,← mul_assoc,
    mul_div_cancel₀ _ h.npos.ne',mul_comm]
  exact ht

def sender : Plan n where
  u := out A
  v := fun _ => arcCount A / n
  T := arcCount A
  η := η
  pos := h.pos
  ep := h.ep
  small := h.small
  large := h.large
  un := out_nonneg A
  vn _ := (div_pos h.pos h.npos).le
  su := rfl
  sv := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ h.npos.ne']
  au := h.full.au
  av := h.uniform_sq.trans (mul_le_mul_of_nonneg_right (by linarith) h.pos.le)
  cu := h.full.cu
  cv i := by
    have hl : (arcCount A/n)^2 ≤ η^2 := pow_le_pow_left₀ (div_pos h.pos h.npos).le
      h.uniform_small 2
    have hle : η^2 ≤ 1 := by nlinarith [h.ep,h.small]
    linarith [h.large]
  overlap := by
    rw [← sum_mul,show (∑ i, out A i) = arcCount A by rfl,mul_comm]
    exact mul_le_mul_of_nonneg_right h.uniform_small h.pos.le

end Thin

end

end ReceiverTest.Isolate
