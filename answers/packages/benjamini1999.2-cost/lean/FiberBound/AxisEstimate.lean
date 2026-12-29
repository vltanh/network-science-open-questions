module

public import FiberBound.AxisEdges
public import FiberBound.AxisSpare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Capacity

lemma first {k s r : ℕ} (hr : r ≤ k) :
    s*r + k * (if s = k then 1 else 0) ≤
    k*s + k * (if s = k ∧ r = k then 1 else 0) := by
  by_cases hs : s = k
  · subst s
    by_cases h : r = k
    · simp [h]
    simp [h]
    simpa [Nat.mul_add] using Nat.mul_le_mul_left k (show r+1 ≤ k by omega)
  simpa [hs,mul_comm] using Nat.mul_le_mul_left s hr

lemma second {k s r : ℕ} (hs : s ≤ k) (hr : r ≤ k) :
    s*r + s + (if r = k then 1 else 0) ≤
      k*s + k * (if r = k then 1 else 0) + (if s = k ∧ r = k then 1 else 0) := by
  by_cases h : r = k
  · subst r
    by_cases h : s = k <;> simp [h,mul_comm]
    omega
  simp [h]
  simpa [Nat.mul_add,mul_comm] using Nat.mul_le_mul_left s (show r+1 ≤ k by omega)

def observed (A : Finset ℕ) (K : Finset Point) (r : Words) :=
  ∑ e ∈ gates A K r, (slots A K e.1).card

lemma first_sum (A : Finset ℕ) (K : Finset Point) (r : Words) :
    edgeCount A K r + A.card * (incoming A K r).card ≤
      A.card * observed A K r + A.card * (double A K r).card := by
  rw [edgeCount,incoming,double,observed,card_filter,card_filter,mul_sum,mul_sum,
      mul_sum,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun e _ => first (slots_le A K (turn e).1)

lemma second_sum (A : Finset ℕ) (K : Finset Point) (r : Words) :
    edgeCount A K r + observed A K r + (outgoing A K r).card ≤
      A.card * observed A K r + A.card * (outgoing A K r).card +
      (double A K r).card := by
  rw [edgeCount,outgoing,double,observed,card_filter,card_filter,mul_sum,mul_sum,
      ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun e _ => second (slots_le A K e.1) (slots_le A K (turn e).1)

lemma double_le (A : Finset ℕ) (K : Finset Point) (r : Words) :
    (double A K r).card ≤ (incoming A K r).card :=
  card_le_card fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

lemma upper (A : Finset ℕ) (h₀ : 0 ∈ A) (K : Finset Point) (r : Words) :
    edgeCount A K r ≤ A.card * K.card := by
  have hs : observed A K r + (loose A K r).card ≤ K.card := space h₀ _ _
  have h₁ := first_sum A K r
  have h₂ := Nat.mul_le_mul_left A.card (double_le A K r)
  have h₃ := Nat.mul_le_mul_left A.card
    (show observed A K r ≤ K.card from le_trans (Nat.le_add_right _ _) hs)
  omega

lemma estimate {k E M S J R T F B : ℝ} (hk : 1 ≤ k)
    (h₁ : E + k*J ≤ k*S + k*T) (h₂ : E + S + R ≤ k*S + k*R + T)
    (h₃ : S+B ≤ M) (h₄ : J+R ≤ 2*F)
    (h₅ : B+J = F) (h₆ : T ≤ J) (hb : 0 ≤ B) :
    2*k*(M-k*T) ≤ (3*k-2)*(2*k*M-2*E) := by
  have hD : k*(F-T) ≤ k*M-E := by
    rw [←h₅]
    nlinarith [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ k)]
  have he : E ≤ (k-1)*M + 2*(k-1)*(F-T) + k*T := by
    have hs : S ≤ M := by linarith
    have hr : R ≤ 2*F-T := by linarith
    have h : 0 ≤ k-1 := by linarith
    linarith [mul_le_mul_of_nonneg_left hs h,mul_le_mul_of_nonneg_left hr h]
  have h₇ := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ k)
  have h₈ := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ k-1)
  linarith

lemma score (A : Finset ℕ) (h₀ : 0 ∈ A) (K : Finset Point) (r : Words) :
    2*(A.card:ℝ)*(K.card - (A.card:ℝ)*(chosen A K r).card) ≤
      (3*(A.card:ℝ)-2)*(2*(A.card:ℝ)*K.card - ∑ v ∈ K, induced (adjacent A) K v) := by
  rw [total_edges A K r, chosen_card]
  apply estimate (S := (observed A K r:ℝ)) (J := (incoming A K r).card)
    (R := (outgoing A K r).card) (F := (full A K).card) (B := (loose A K r).card)
  · exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩)
  · exact_mod_cast first_sum A K r
  · exact_mod_cast second_sum A K r
  · exact_mod_cast space h₀ K r
  · exact_mod_cast endpoints h₀ K r
  · exact_mod_cast start_count A K r
  · exact_mod_cast double_le A K r
  · positivity

end Capacity

/-- Full incoming pairs yield disjoint ports and a bound on the finite score. -/
theorem gateEstimate (A : Finset ℕ) (h₀ : 0 ∈ A) (K : Finset Point) :
    ∃ Q : Finset Words, fits A K Q ∧
      2*(A.card:ℝ)*(K.card - (A.card:ℝ)*Q.card) ≤
        (3*(A.card:ℝ)-2)*(2*(A.card:ℝ)*K.card - ∑ v ∈ K, induced (adjacent A) K v) := by
  exact ⟨chosen A K 1,fits_chosen A K 1,Capacity.score A h₀ K 1⟩

end Axis

end FiberBound
