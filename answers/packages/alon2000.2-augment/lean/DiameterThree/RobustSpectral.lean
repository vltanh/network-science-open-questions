module

public import DiameterThree.Leverage
public import DiameterThree.Shifted

@[expose] public section

namespace DiameterThree.Robust

open Finset Matrix DiameterThree.Compress
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
variable {A U : Kernel V} {x : V → ℝ} {d c : ℝ} {T : Finset V}

lemma coefficient_le_one (hc : c < 1 / Real.sqrt 8) : c ≤ 1 :=
  hc.le.trans ((div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr (by norm_num)))

lemma energy_bound (f : Axes A U x) (h : Flat A d) (hz : DiscreteEntries A) (hd : 0 ≤ d)
    (hs : (∑ i ∈ T, surplus (ball A d) i) ≤ (Fintype.card V:ℝ) * Real.sqrt d) :
    (∑ j ∈ T, ∑ i, ((A*U) j i)^2) ≤ (Fintype.card V:ℝ) * (d + Real.sqrt d) := by
  apply le_trans (b := ∑ j ∈ T, (d + surplus (ball A d) j))
  · refine sum_le_sum fun j _ => ?_
    rw [f.rowSquare h.sym]
    exact (square_range h hz j).2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ T)) hd) hs

lemma inner_bound (f : Axes A U x) (h : Flat A d) (hz : DiscreteEntries A) (hd : 4 ≤ d)
    (ht : ∀ i ∈ T, surplus (ball A d) i ≤ d)
    (hs : (∑ i ∈ T, surplus (ball A d) i) ≤ c * Fintype.card V * Real.sqrt d) :
    (∑ j ∈ T, surplus (ball A d) j * ∑ i ∈ univ.filter (fun i => |x i| ≤ 1), (U j i)^2) ≤
      (1 / 2 + 10 / Real.sqrt d) * (c * Fintype.card V * Real.sqrt d) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (leverage f h hz hd j (ht j hj)) (surplus_nonneg _ _)

/-- Large compressed blocks with sufficiently little surplus contradict
the logarithmic estimate for the shifted determinant. -/
lemma obstruction (c K : ℝ) (hc : 0 < c) (hc' : c < 1 / Real.sqrt 8) (hK : 0 < K) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀, ∀ (V : Type) [Fintype V] [Nonempty V] (A : Kernel V) (T : Finset V),
      Flat A d → DiscreteEntries A → (∀ i j, ∃ z : ℤ, A i j = z) →
      (∀ i ∈ T, ∀ j ∈ T, 1 ≤ ball A d i j) →
      (∀ i ∈ T, surplus (ball A d) i ≤ d) →
      (∑ i ∈ T, surplus (ball A d) i) ≤ c * Fintype.card V * Real.sqrt d →
      (8 * (#Tᶜ:ℝ) + 4) * Real.sqrt d ≤ K * Fintype.card V → False := by
  obtain ⟨d₀,fail⟩ := logObstruction c K hc hc' hK
  refine ⟨max 4 d₀, ?_⟩
  intro d hd V _ _ A T h hz hint hcover ht hs hsmall
  obtain ⟨h4,h₀⟩ := max_le_iff.mp hd
  obtain ⟨U,x,f⟩ := axes A h.sym
  have hd0 : 0 ≤ d := by linarith
  have hdata : Data T (ball A d) U (A*U) x (fun i => poly d (x i)) :=
    ⟨h.sym_ball, hcover, f.walk d, f.square⟩
  obtain ⟨w,hw,hi⟩ := weight_certificate hdata
  obtain ⟨hshift,hlog⟩ := log_det f hint
  have hs' := hs.trans (show c * Fintype.card V * Real.sqrt d ≤
      (Fintype.card V:ℝ) * Real.sqrt d by
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (coefficient_le_one hc'))
  apply fail d h₀ V x w (f.spectrum h) hshift hlog
  · simpa using hw.range
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hsmall
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have a := hw.rank
    rw [card_univ, loss] at a
    linarith only [a]
  · exact hw.energy.trans (energy_bound f h hz hd0 hs')
  · apply hw.defect.trans
    simpa only [f.norm, mul_one] using hs'
  · exact hi.trans (inner_bound f h hz h4 ht hs)

end
end DiameterThree.Robust
