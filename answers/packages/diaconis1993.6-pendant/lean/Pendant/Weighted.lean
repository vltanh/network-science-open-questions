module

public import Pendant.Restriction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma centered_iff {X : Type} (S : Finset X) (E : (X → ℝ) → ℝ) (γ : ℝ)
    (hγ : 0 ≤ γ) (hs : 0 < S.card) (hE : ∀ f a, E (fun i => f i - a) = E f) :
    Controls (fun f z => ∑ i ∈ S, (f i-z)^2) E γ ↔
      ∀ f, (∑ i ∈ S, f i) = 0 → γ*(∑ i ∈ S, f i^2) ≤ E f := by
  constructor
  · intro h f hf
    obtain ⟨z,hz⟩ := h f
    dsimp only at hz
    rw [constants_orthogonal S f hf z] at hz
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hγ).trans hz
  · intro h f
    let z := (∑ i ∈ S, f i)/(S.card:ℝ)
    have hp : 0 < (S.card:ℝ) := by exact_mod_cast hs
    have hz : ∑ i ∈ S, (f i-z) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hp.ne').symm
    exact ⟨z,(h (fun i => f i-z) hz).trans_eq (hE f z)⟩

omit [DecidableEq V] in
private lemma centered_walk (w : V → V → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hn : 0 < Fintype.card V) :
    Controls vertexCounting (weightedVertex w) γ ↔
      ∀ g, (∑ i, g i) = 0 → γ*(∑ i, g i^2) ≤ weightedVertex w g :=
  centered_iff univ _ γ hγ (by rwa [card_univ])
    (fun _ _ => by simp only [weightedVertex,sub_sub_sub_cancel_right])

private lemma centered_slice (w : V → V → ℝ) (r : ℕ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hn : r < Fintype.card V) :
    Controls (exclusionCounting r) (weightedExclusion w r) γ ↔
      ∀ f, (∑ A ∈ layer V r, f A) = 0 → γ*(∑ A ∈ layer V r, f A^2) ≤
        weightedExclusion w r f :=
  centered_iff (layer V r) _ γ hγ
    (by rw [layer,card_powersetCard,card_univ]; exact Nat.choose_pos hn.le)
    (fun _ _ => by simp only [weightedExclusion,rateEnergy,moveEnergy,sub_sub_sub_cancel_right])

private lemma exclusion_nonneg (w : V → V → ℝ) (r : ℕ) (hw : ∀ i j, 0 ≤ w i j)
    (f : Finset V → ℝ) : 0 ≤ weightedExclusion w r f :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j)
    (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)

omit [DecidableEq V] in
private lemma singleton_layer (r : ℕ) (f : Finset V → ℝ)
    (hr : ¬(0 < r ∧ r < Fintype.card V)) (hf : ∑ A ∈ layer V r, f A = 0) :
    ∑ A ∈ layer V r, f A^2 = 0 := by
  apply sum_eq_zero
  intro A hA
  have ha := mem_layer.mp hA
  have hsub (B) (hB : B ∈ layer V r) : A = B := by
    have hb := mem_layer.mp hB
    by_cases h : r = 0
    · rw [card_eq_zero.mp (ha.trans h),card_eq_zero.mp (hb.trans h)]
    have hrn : r = Fintype.card V := by have := card_le_univ A; omega
    exact (eq_univ_of_card A (ha.trans hrn)).trans (eq_univ_of_card B (hb.trans hrn)).symm
  rw [sum_eq_single_of_mem A hA (fun B hB h => (h (hsub B hB).symm).elim)] at hf
  simp [hf]

private lemma residual_energy (w : V → V → ℝ) (r : ℕ) (f R : Finset V → ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V) (hz : ∀ i, siteTotal r R i = 0)
    (he : ∀ A, R A = f A - linearPart r f A) :
    weightedExclusion w r f = siteCount V r / projectionScale V r * weightedVertex w (siteMean r f)
      + weightedExclusion w r R := by
  rw [weightedExclusion,weightedVertex,weightedExclusion,rateEnergy,rateEnergy,rateEnergy,
    ← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  apply congrArg (· / (2:ℝ))
  apply sum_congr rfl
  intro i _
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij,moveEnergy_self]
  obtain ⟨h₁,h₂⟩ := linear_move r f R hr hn hz he i j hij
  rw [h₁,h₂]
  ring

private lemma weighted_forward (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (w : W → W → ℝ), (∀ i j, 0 ≤ w i j) → (∀ i j, w i j = w j i) →
      Controls vertexCounting (weightedVertex w) γ →
      ∀ (r : ℕ) (f : Finset W → ℝ), (∑ A ∈ layer W r, f A) = 0 →
        γ*(∑ A ∈ layer W r, f A^2) ≤ weightedExclusion w r f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ hc w hw hsym hwalk r f hf
    by_cases h : 0 < r ∧ r < Fintype.card W
    · obtain ⟨hr,hn⟩ := h
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
      let R := fun A => f A - linearPart r f A
      have hz : ∀ i, siteTotal r R i = 0 := linear_fibers r f hr hn hf
      have he : ∀ A, R A = f A - linearPart r f A := fun _ => rfl
      have hR : (∑ A ∈ layer W r, R A) = 0 := by
        simp only [R,sum_sub_distrib,hf,linear_centered r f hr hf,sub_self]
      have hl := (centered_walk w γ hγ (Nat.zero_lt_of_lt hn)).mp hwalk _
        (siteMean_sum r f hf)
      have hrem : γ*(∑ A ∈ layer W r, R A^2) ≤ weightedExclusion w r R := by
        cases r with
        | zero => exact (Nat.lt_irrefl _ hr).elim
        | succ k =>
          have hsize : Fintype.card (remaining x) < n := (remaining_size x).trans_eq hc
          obtain ⟨hwalk',hE⟩ := reduction w x k hw hsym
          have hi := ih _ hsize rfl (reducedRates w x) (reduced_nonneg w x hw)
            (reduced_symm w x hsym) (hwalk' γ hγ hwalk)
          have h₁ : (∑ B ∈ layer (remaining x) k, R (insert x (includeRemaining x B))) = 0 :=
            (on_layer x k R).trans (hz x)
          have h₀ : (∑ B ∈ layer (remaining x) (k+1), R (includeRemaining x B)) = 0 := by
            rw [layer_parts x k R,h₁,add_zero] at hR
            exact hR
          rw [layer_parts x k (fun A => R A^2),mul_add]
          exact (add_le_add (hi (k+1) (fun B => R (includeRemaining x B)) h₀)
            (hi k (fun B => R (insert x (includeRemaining x B))) h₁)).trans (hE R)
      obtain ⟨hnorm,hlin⟩ := linear_norms r f R hn hz he
      rw [hnorm,hlin,mul_add,residual_energy w r f R hr hn hz he,mul_left_comm γ]
      exact add_le_add (mul_le_mul_of_nonneg_left hl
        (div_pos (siteCount_pos r hn) (scale_pos r hr hn)).le) hrem
    · rw [singleton_layer r f h hf,mul_zero]
      exact exclusion_nonneg w r hw f

/-- Equality of weighted walk and exclusion admissibilities. See `thm:unit`. -/
theorem weightedComparison {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (r : ℕ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hr : 0 < r) (hn : r < Fintype.card V) (γ : ℝ) :
    Controls vertexCounting (weightedVertex w) γ ↔
      Controls (exclusionCounting r) (weightedExclusion w r) γ := by
  rcases le_total 0 γ with hγ|hγ
  · constructor
    · intro h
      exact (centered_slice w r γ hγ hn).mpr (weighted_forward γ hγ _ rfl w hw hsym h r)
    · intro h
      apply (centered_walk w γ hγ (Nat.zero_lt_of_lt hn)).mpr
      intro g hg
      obtain ⟨hz,hnorm,hE⟩ := additiveLift w r g hr hn hg
      have hlin := (centered_slice w r γ hγ hn).mp h _ hz
      rw [hnorm,hE,mul_left_comm γ] at hlin
      exact le_of_mul_le_mul_left hlin (mul_pos (scale_pos r hr hn) (siteCount_pos r hn))
  · constructor
    · intro _ f
      exact ⟨0,(mul_nonpos_of_nonpos_of_nonneg hγ (sum_nonneg fun _ _ => sq_nonneg _)).trans
        (exclusion_nonneg w r hw f)⟩
    · intro _ g
      exact ⟨0,(mul_nonpos_of_nonpos_of_nonneg hγ (sum_nonneg fun _ _ => sq_nonneg _)).trans
        (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
          mul_nonneg (hw i j) (sq_nonneg _)) (by norm_num))⟩

lemma countingComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (hr : 0 < r) (hn : r < Fintype.card V) :
    CaputoLiggettRichthammer G r := by
  let w := fun i j => if G.Adj i j then (1:ℝ) else 0
  have hw : ∀ i j, 0 ≤ w i j := by intro i j; unfold w; split <;> norm_num
  have hs : ∀ i j, w i j = w j i := by
    intro i j
    by_cases h : G.Adj i j
    · simp [w,h,h.symm]
    · simp [w,h,show ¬ G.Adj j i from fun p => h p.symm]
  have hv : weightedVertex w = vertexEnergy G := by
    funext g
    simp [weightedVertex,rateEnergy,w,vertexEnergy,ite_mul]
  have hE : weightedExclusion w r = exclusionEnergy G r := by
    funext f
    simp [weightedExclusion,rateEnergy,w,exclusionEnergy,ite_mul]
  intro γ
  rw [← hv,← hE]
  exact weightedComparison w r hw hs hr hn γ

end Pendant
