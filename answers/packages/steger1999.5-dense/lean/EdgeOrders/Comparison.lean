module

public import EdgeOrders.Swaps

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type}

private theorem localMass {V : Type} (p q : V → ℝ) (c : ℝ)
    (h : ∀ x, c*q x ≤ p x) (A : Finset V) : c*mass q A ≤ mass p A := by
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun i _ => h i

/-- A pointwise lower bound ensures one-run success. See `lem:success`. -/
theorem success {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hq : mass q univ = 1) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ := by
  simpa [hq] using localMass p q c h univ

/-- Total variation bound after conditioning on success. See `thm:restart`. -/
theorem restart {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x)
    (A : Finset V) : |mass p A / mass p univ - mass q A| ≤ 1-c := by
  have ht := success p q c hq h
  have hs := lt_of_lt_of_le hc ht
  have hu (B : Finset V) : 0 ≤ mass q B := sum_nonneg fun i _ => hn i
  have hb (B : Finset V) : c * mass q B ≤ mass p B / mass p univ := by
    rw [le_div_iff₀ hs]
    exact (mul_le_of_le_one_right (mul_nonneg hc.le (hu B)) hp).trans
      (localMass p q c h B)
  have h₁ : mass q A + mass q Aᶜ = 1 := (sum_add_sum_compl A q).trans hq
  have h₂ : mass p A / mass p univ + mass p Aᶜ / mass p univ = 1 := by
    rw [← add_div]
    unfold mass
    rw [sum_add_sum_compl]
    exact div_self hs.ne'
  have h₃ : 0 ≤ 1-c := by linarith
  apply abs_le.mpr
  constructor
  · nlinarith [hb A, mul_nonneg h₃ (hu Aᶜ)]
  · nlinarith [hb Aᶜ, mul_nonneg h₃ (hu A)]

end EdgeOrders
