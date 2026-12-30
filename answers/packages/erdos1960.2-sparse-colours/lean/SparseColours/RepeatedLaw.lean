module

public import SparseColours.RepeatedLawGlobal
public import SparseColours.Interior

@[expose] public section

open Filter
open Real (exp sqrt)
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open Occ

variable {q n r m : ℕ} [NeZero q] {μ B c A δ T u : ℝ}

/-- A first crossing of a nearby distribution function lies in the central window,
as does its predecessor. -/
private lemma central_pair {P : ℕ → ℝ} (hv : CrossLaw μ B n P) (hB : 0 < B)
    (hu : 0 < u) (hu' : u < 1) (hn : 1 ≤ n) (hm : 0 < m)
    (hl : halfGap u ≤ P m) (hr : halfGap u ≤ 1-P (m-1)) :
    |(m:ℝ)-μ| ≤ (centralSize B u + 1) * sqrt n ∧
      |((m-1:ℕ):ℝ)-μ| ≤ (centralSize B u + 1) * sqrt n := by
  have h₀ : 0 ≤ centralSize B u * sqrt n := by unfold centralSize; positivity
  have h₁ : μ-m ≤ centralSize B u * sqrt n := by
    rcases le_total μ (m:ℝ) with h|h
    · exact (sub_nonpos.mpr h).trans h₀
    exact tail_distance hu hu' hB hl (hv.below m h)
  have h₂ : ((m-1:ℕ):ℝ)-μ ≤ centralSize B u * sqrt n := by
    rcases le_total ((m-1:ℕ):ℝ) μ with h|h
    · exact (sub_nonpos.mpr h).trans h₀
    exact tail_distance hu hu' hB hr (hv.above _ h)
  rw [Nat.cast_sub hm,Nat.cast_one] at h₂ ⊢
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h₁,h₂,sqrtn_one hn]

private lemma draw_near (hv : CrossLaw μ B n (failureProb (Fin n) q r))
    (hB : 0 < B) (hu : 0 < u) (hu' : u < 1) (hn : 1 ≤ n)
    (h : LocalBound n μ c A δ (failureProb (Fin n) q r))
    (hs : (centralSize B u+1) * sqrt n ≤ δ*n)
    (he : T / sqrt n < halfGap u)
    (hd : ∀ i, |failureProb (Fin n) q r i - drawFailure q n r i| ≤ T / sqrt n) :
    let j := drawQuantile q n r u
    u ≤ drawFailure q n r j ∧ |(j:ℝ)-μ| ≤ (centralSize B u+1) * sqrt n ∧
      |failureProb (Fin n) q r j - u| ≤ (A+T) / sqrt n := by
  intro j
  have h₁ : 2 * halfGap u ≤ u := by unfold halfGap; linarith only [min_le_left u (1-u)]
  have h₂ : 2 * halfGap u ≤ 1-u := by unfold halfGap; linarith only [min_le_right u (1-u)]
  let I := {i : ℕ | u ≤ drawFailure q n r i}
  have hI : I.Nonempty := by
    let i := crossingQuantile (Fin n) q r 1
    refine ⟨i,?_⟩
    change u ≤ drawFailure q n r i
    have hi : 1 ≤ failureProb (Fin n) q r i := crossing_cdf _ _ _ le_rfl
    linarith only [hi,h₂,he,(abs_le.mp (hd i)).2,gap_pos hu hu']
  have hj : u ≤ drawFailure q n r j := Nat.sInf_mem hI
  have hl : halfGap u ≤ failureProb (Fin n) q r j := by
    linarith only [hj,h₁,he,(abs_le.mp (hd j)).1]
  have hj' : 0 < j := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,empty_good] at hl
    exact (gap_pos hu hu').not_ge hl
  have hb : drawFailure q n r (j-1) < u := by
    apply lt_of_not_ge
    intro hx
    exact (Nat.sub_lt hj' (by decide : 0 < 1)).not_ge (Nat.sInf_le (s:=I) hx)
  have hr : halfGap u ≤ 1 - failureProb (Fin n) q r (j-1) := by
    linarith only [h₂,hb,he,(abs_le.mp (hd (j-1))).2]
  obtain ⟨hpos,hprev⟩ := central_pair hv hB hu hu' hn hj' hl hr
  refine ⟨hj,hpos,?_⟩
  have hi := (h.step (j-1) (hprev.trans hs)).2
  rw [Nat.sub_add_cancel hj'] at hi
  have hA := div_nonneg h.large.le (Real.sqrt_nonneg (n:ℝ))
  rw [add_div,abs_le]
  constructor
  · linarith only [hj,(abs_le.mp (hd j)).1,hA]
  · linarith only [hb,hi,(abs_le.mp (hd (j-1))).2]

private theorem quantile_bound (finite : FiniteComparison) (q : ℕ) [NeZero q]
    (hq : 3 ≤ q) (R : ℕ) (hu : 0 < u) (hu' : u < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      u ≤ drawFailure q n r (drawQuantile q n r u) ∧
      |(drawQuantile q n r u : ℝ) - crossingQuantile (Fin n) q r u| ≤ C := by
  obtain ⟨T,hT,hd⟩ := global_bound finite q hq R
  obtain ⟨c,A,δ,hc,hA,hδ,hl⟩ := local_controls hq R
  obtain ⟨B,hB,hv⟩ := law_uniform hq R
  let D := centralSize B u+1
  let a := c * exp (-A*D^2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨((A+T)+A)/a,by positivity,?_⟩
  filter_upwards [hd,hl,hv,root_scale D hδ,eventually_ge_atTop 1,
    (charge_zero T).eventually_lt_const (gap_pos hu hu')] with n hd' hl' hv' hs hn he
  intro r hr
  obtain ⟨h₁,h₂⟩ := near_quantile (hv' _ hr) hB hu hu' hn (hl' _ hr) hs
  obtain ⟨hj,h₃,h₄⟩ := draw_near (hv' _ hr) hB hu hu' hn (hl' _ hr) hs he (hd' _ hr).2.2
  refine ⟨hj,?_⟩
  have h := ((hl' _ hr).slope hn hs h₁ h₃).1.trans
    ((abs_sub_le _ u _).trans (add_le_add h₄ ((abs_sub_comm u _).le.trans h₂)))
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc,← add_div] at h
  rw [le_div_iff₀ ha,mul_comm]
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < sqrt n)).mp h

theorem sampling_law (finite : FiniteComparison) : SamplingLaw where
  mixed Γ := by
    obtain ⟨C,hC,h⟩ := finite Γ
    exact ⟨C,hC,h.mono fun n hn q _ hq r => (hn q hq r).1⟩
  global := global_bound finite
  quantiles q _ hq R := quantile_bound finite q hq R

end SparseColours.Repeated
