module

public import RankTilt.Bernoulli

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

def binWeight (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p^k * (1-p)^(m-k) * m.choose k

private theorem bin_step {m k : ℕ} (p : ℝ) (hk : k < m) :
    binWeight m p (k+1) * ((k+1:ℝ)*(1-p)) = binWeight m p k * ((m-k:ℝ)*p) := by
  have h : (m.choose (k+1):ℝ)*(k+1:ℝ) = (m.choose k:ℝ)*(m-k:ℝ) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq m k
  unfold binWeight
  rw [show m-k = m-(k+1)+1 by omega,pow_succ,pow_succ]
  linear_combination (p^k * (1-p)^(m-(k+1)) * p * (1-p)) * h

private theorem bin_mode {m t : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (he : m*p = t)
    (ht : t ≤ m) :
    ∀ k ≤ m, binWeight m p k ≤ binWeight m p t := by
  have hp₁ := sub_pos.mpr hp'
  have hn (k : ℕ) : 0 ≤ binWeight m p k := by unfold binWeight; positivity
  have h (k : ℕ) : 0 < (k+1:ℝ)*(1-p) := by positivity
  have inc (k : ℕ) (hk : k < t) : binWeight m p k ≤ binWeight m p (k+1) := by
    apply le_of_mul_le_mul_right _ (h k)
    rw [bin_step _ (by omega)]
    have h₁ : (k:ℝ)+1 ≤ t := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hn _)
  have dec (k : ℕ) (hk : t ≤ k) (hk' : k < m) : binWeight m p (k+1) ≤ binWeight m p k := by
    apply le_of_mul_le_mul_right _ (h k)
    rw [bin_step _ hk']
    have h₁ : (t:ℝ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hn _)
  intro k hk
  rcases le_total k t with h₀|h₀
  · clear hk
    exact Nat.decreasingInduction (motive:=fun j _ => binWeight m p j ≤ binWeight m p t)
      (fun j hj ih => (inc j hj).trans ih) le_rfl h₀
  · induction k, h₀ using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih => exact (dec k h hk).trans (ih (by omega))

theorem bin_mode_lower {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    1 ≤ (m+1:ℝ) * binWeight m ((t:ℝ)/m) t := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [binWeight,div_self hm'.ne']
  let p := (t:ℝ)/m
  have hp : p < 1 := (div_lt_one hm').mpr (Nat.cast_lt.mpr h)
  have h₁ := bin_mode (p:=p) (by unfold p; positivity) hp (mul_div_cancel₀ _ hm'.ne') ht
  have h₂ : 1 = ∑ k ∈ range (m+1), binWeight m p k := by
    rw [show (1:ℝ) = (p+(1-p))^m by simp,add_pow]
    rfl
  exact h₂.trans_le ((sum_le_sum fun k hk => h₁ k (Nat.le_of_lt_succ (mem_range.mp hk))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]))

/-- Conditioning independent Bernoulli labels on their mean size costs a factor of at most m+1. -/
theorem subsetConditioning {V : Type} [Fintype V] {m t : ℕ} (hm : 0 < m)
    (hc : Fintype.card V = m) (ht : t ≤ m) (g : Finset V → ℝ) (hg : ∀ S, 0 ≤ g S) :
    (∑ S ∈ powersetCard t univ, g S) / (m.choose t : ℝ) ≤
      (m+1:ℝ) * bern ((t:ℝ)/m) univ g := by
  let p := (t:ℝ)/m
  let w := p^t*(1-p)^(m-t)
  let A := powersetCard t (univ : Finset V)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one hm').mpr (Nat.cast_le.mpr ht))
  have h₁ : 1 ≤ (m+1:ℝ)*(w*m.choose t) := bin_mode_lower hm ht
  have h₂ : w*(∑ S ∈ A, g S) ≤ bern p univ g := by
    have h : A ⊆ (univ : Finset V).powerset :=
      fun _ hS => mem_powerset.mpr (mem_powersetCard.mp hS).1
    unfold bern
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun S _ _ =>
      mul_nonneg (by positivity) (hg S)))
    exact (sum_congr rfl fun S hS => by rw [card_univ,hc,(mem_powersetCard.mp hS).2]).le
  have h₃ : 0 < (m.choose t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [div_le_iff₀ h₃]
  have h₄ : 0 ≤ ∑ S ∈ A, g S := sum_nonneg (fun _ _ => hg _)
  linear_combination (∑ S ∈ A, g S)*h₁

end RankTilt
