module

public import DiameterThree.Envelope
public import DiameterThree.RobustRetain
public import DiameterThree.RobustSpectral

@[expose] public section

namespace DiameterThree.Robust

lemma order_bound {d n c : ℝ} (hd : 4 ≤ d) (hn : 0 ≤ n) (hc : c ≤ 1)
    (hp : 0 < n * (n - volume d + c * Real.sqrt d)) :
    Real.sqrt d ≤ n := by
  have h0 : 0 ≤ d := by linarith
  have hvol : d ≤ volume d := by
    unfold volume
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ d by linarith) (sq_nonneg d)]
  have hs : 2 * Real.sqrt d ≤ d := by nlinarith [Real.sq_sqrt h0]
  linarith only [hvol, hs, pos_of_mul_pos_right hp hn,
    mul_le_of_le_one_left (Real.sqrt_nonneg d) hc]

lemma failure_budget {ε n d m t c w : ℝ} (hn : 0 ≤ n) (hc : 1 / Real.sqrt 8 - ε ≤ c)
    (h : w + n * t ≤ 2 * m * (d^2 + (d+1) * max t 0))
    (hf : 2 * m * ((1+ε) * d^2 + (d+1) * max t 0) <
      n * (t + (1 / Real.sqrt 8 - ε) * Real.sqrt d)) :
    w + 2 * m * ε * d^2 ≤ c * n * Real.sqrt d := by
  linarith only [h, hf, mul_le_mul_of_nonneg_right hc (mul_nonneg hn (Real.sqrt_nonneg d))]

end DiameterThree.Robust

namespace DiameterThree

open Finset Robust Compress
open scoped Classical

/-- An augmentation cost near the Moore bound, uniform in the starting order. See `thm:robustMoore`. -/
theorem robustMoore (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      Bounded G D → Three (G ⊔ H) →
      let n : ℝ := Fintype.card V
      let t : ℝ := n - moore D
      n * (t + (1 / Real.sqrt 8 - ε) * Real.sqrt D) ≤
        2 * (#H.edgeFinset : ℝ) * ((1+ε)*(D:ℝ)^2 + (D+1:ℝ)*max t 0) := by
  obtain ⟨c,hc,hc'⟩ := exists_between
    (max_lt (show 0 < 1 / Real.sqrt 8 by positivity) (sub_lt_self _ hε))
  obtain ⟨hc0,hcε⟩ := max_lt_iff.mp hc
  have hc1 := coefficient_le_one hc'
  obtain ⟨d₀,fail⟩ := obstruction c (12 + 16/ε) hc0 hc' (by positivity)
  obtain ⟨D₀,h₀⟩ := exists_nat_gt (max 4 d₀)
  refine ⟨D₀, ?_⟩
  intro D hD V _ G H hd hr n t
  have hcut := h₀.le.trans (Nat.cast_le.mpr hD)
  obtain ⟨h4,hmin⟩ := max_le_iff.mp hcut
  have h1 : 1 ≤ (D:ℝ) := by linarith
  rw [show t = n - volume D from by dsimp [t]; rw [volume_cast D (by exact_mod_cast h1)]]
  by_contra! hf
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs := order_bound h4 hn (hcε.le.trans hc1) (lt_of_le_of_lt (by positivity) hf)
  have hpos : 0 < n := lt_of_lt_of_le (Real.sqrt_pos_of_pos (by linarith)) hs
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hpos)
  let A := padded G D
  let B := ball A D
  let T := retain (remote G H) B D
  have h : Model G A D := padded_model G D hd
  have hg := failure_budget hn hcε.le (surplus_budget h hr) hf
  have hw : 0 ≤ ∑ i ∈ remote G H, surplus B i := sum_nonneg fun i _ => surplus_nonneg _ _
  have hsub : T ⊆ remote G H := retain_subset _ _ _
  apply fail D hmin V A T h.toFlat (fun i j => (padded_entry G D i j).2) (padded_integer G D)
  · exact fun _ hi _ hj => remote_cover h hr (hsub hi) (hsub hj)
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact (retain_budget _ _ _).trans (le_trans (le_add_of_nonneg_right (by positivity)) hg)
  · apply size_bound h1 hs hε (by positivity) hw (excluded h H) (discarded _ _ _)
    apply hg.trans
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hc1

end DiameterThree
