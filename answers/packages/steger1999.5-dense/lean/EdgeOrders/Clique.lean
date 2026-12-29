module

public import EdgeOrders.Propagation
public import EdgeOrders.Terminal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

private theorem reciprocal_tangent {ι : Type} (T : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ T, 0 < y i) :
    1 + (∑ i ∈ T, (1 - y i)) ≤ (∏ i ∈ T, y i)⁻¹ := by
  have hp := prod_pos hy
  apply le_trans _ ((Real.add_one_le_exp (Real.log (∏ i ∈ T, y i)⁻¹)).trans_eq
    (Real.exp_log (inv_pos.mpr hp)))
  rw [Real.log_inv,Real.log_prod (fun i hi => (hy i hi).ne'),← sum_neg_distrib,add_comm]
  exact add_le_add_left (sum_le_sum (fun i hi => by
    linarith [Real.log_le_sub_one_of_pos (hy i hi)])) _

/-- Jensen's inequality for a product of reciprocals over a finite set. -/
theorem reciprocal_mean {ι κ : Type} (A : Finset κ) (T : Finset ι)
    (x : κ → ι → ℝ) (z : ι → ℝ) (ha : A.Nonempty)
    (hx : ∀ a ∈ A, ∀ i ∈ T, 0 < x a i)
    (hz : ∀ i ∈ T, (∑ a ∈ A, x a i) = A.card * z i) :
    A.card * (∏ i ∈ T, (z i)⁻¹) ≤ ∑ a ∈ A, ∏ i ∈ T, (x a i)⁻¹ := by
  have hz' (i : ι) (hi : i ∈ T) : 0 < z i := by
    have h := sum_pos (s:=A) (fun a h => hx a h i hi) ha
    rw [hz i hi] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hu (i : ι) (hi : i ∈ T) : (∑ a ∈ A, (1 - x a i / z i)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    simp only [div_eq_mul_inv]
    rw [← sum_mul,hz i hi,mul_inv_cancel_right₀ (hz' i hi).ne',sub_self]
  have he : (A.card:ℝ) = ∑ a ∈ A, (1 + ∑ i ∈ T, (1 - x a i / z i)) := by
    rw [sum_add_distrib,sum_comm, sum_eq_zero hu, sum_const,nsmul_eq_mul,mul_one,add_zero]
  rw [he,sum_mul,prod_inv_distrib]
  refine sum_le_sum (fun a ha' => ?_)
  have h := reciprocal_tangent T (fun i => x a i / z i)
    (fun i hi => div_pos (hx a ha' i hi) (hz' i hi))
  apply (mul_le_mul_of_nonneg_right h (inv_pos.mpr (prod_pos hz')).le).trans_eq
  rw [prod_div_distrib,inv_div, prod_inv_distrib]
  have hp := prod_pos hz'
  field_simp

theorem terminal_on_fiber {E : Type} [DecidableEq E] (G I : Finset E)
    (hi : I ⊆ G) (w : Finset E → ℝ) :
    (I.card.factorial : ℝ) *
      (∑ π ∈ fiber G I, ∏ t ∈ Ioc 0 G.card, w (residualSet π t)) =
    (∑ π ∈ fiber G I, ∏ t ∈ Ioc I.card G.card, w (residualSet π t)) *
      orderSum (fun S _ => w S) I := by
  let b := fun π : Fin G.card ≃ ↥G => ∏ t ∈ Ioc I.card G.card, w (residualSet π t)
  let W := fun π => if residualSet π I.card = I then b π else 0
  have he : exterior I.card W := by
    intro π ρ h
    have hb : b π = b ρ := by
      refine prod_congr rfl (fun t ht => ?_)
      rw [residual_eq π ρ t (fun i hh => h i ((mem_Ioc.mp ht).1.le.trans hh))]
    unfold W
    rw [hb,residual_eq π ρ _ h]
  have hw (f : (Fin G.card ≃ ↥G) → ℝ) :
      (∑ π, W π * f π) = ∑ π ∈ fiber G I, b π * f π := by
    simp [fiber,sum_filter,W,ite_mul]
  have ht := terminalAverage G G.card I.card (card_le_card hi) w W he
  rw [hw,hw] at ht
  rw [sum_mul]
  convert ht using 1
  · congr 1
    refine sum_congr rfl (fun π _ => ?_)
    rw [mul_comm, prod_Ioc_consecutive _ (Nat.zero_le _) (card_le_card hi)]
  · refine sum_congr rfl (fun π hπ => ?_)
    rw [(mem_fiber π).mp hπ]

variable {V : Type} [LinearOrder V] [Fintype V] {G I : Finset (V × V)} {d : ℕ}

def ratio (G S : Finset (V × V)) : ℝ := pairCount S.card / available G S

theorem pairCount_pos {t : ℕ} (ht : 0 < t) : 0 < pairCount t := by
  have h : (1:ℝ) ≤ t := Nat.one_le_cast.mpr ht
  unfold pairCount
  exact mul_pos (by linarith) (by linarith)

theorem prefix_bound (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+3 ≤ G.card) (T : Finset ℕ)
    (hT : ∀ t ∈ T, 0 < t ∧ I.card ≤ t ∧ t ≤ G.card) :
    (fiber G I).card * (∏ t ∈ T, (1 - forcedMean G I d t / pairCount t)⁻¹) ≤
      ∑ π ∈ fiber G I, ∏ t ∈ T, ratio G (residualSet π t) := by
  let x := fun (π : Fin G.card ≃ ↥G) (t : ℕ) =>
    available G (residualSet π t) / pairCount t
  let z := fun (t : ℕ) => 1 - forcedMean G I d t / pairCount t
  have hp (π : Fin G.card ≃ ↥G) (t : ℕ) (ht : t ∈ T) : 0 < x π t := by
    obtain ⟨ht',_,hu⟩ := hT t ht
    have hn := card_pos.mp (ht'.trans_eq (residual_card π hu).symm)
    exact div_pos (available_pos hg (residual_subset π t) hn) (pairCount_pos ht')
  have ha := fiber_pos hi
  have hz (t : ℕ) (ht : t ∈ T) :
      (∑ π ∈ fiber G I, x π t) = (fiber G I).card * z t := by
    obtain ⟨ht',hl,hu⟩ := hT t ht
    have hp' := pairCount_pos ht'
    have hh := conditionalDeficit G I d t hg hr hi hc hl hu
    rw [conditioned,div_eq_iff (Nat.cast_ne_zero.mpr ha.ne')] at hh
    have hx (π : Fin G.card ≃ ↥G) :
        x π t = 1 - blocked G (residualSet π t) * (pairCount t)⁻¹ := by
      have he := pairPartition G _ hg (residual_subset π t)
      rw [residual_card π hu] at he
      unfold x
      field_simp
      linarith
    rw [sum_congr rfl (fun π _ => hx π),sum_sub_distrib,← sum_mul,hh,sum_const,nsmul_eq_mul]
    unfold z
    ring
  apply (reciprocal_mean _ _ x z (card_pos.mp ha) (fun π _ => hp π) hz).trans_eq
  refine sum_congr rfl (fun π _ => prod_congr rfl (fun t ht => ?_))
  rw [ratio,residual_card π (hT t ht).2.2]
  exact inv_div _ _


private theorem clique_fiber_bound (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+3 ≤ G.card) (hs : saturated G I) :
    (Nat.factorial (2*I.card) : ℝ) / (2^I.card * G.card.descFactorial I.card) *
      (forcedProduct G I d / degreeWeight (degree I)) * G.card.factorial ≤
      ∑ π ∈ fiber G I, ∏ t ∈ Ioc 0 G.card, ratio G (residualSet π t) := by
  have hp := degreeWeight_pos (degree I)
  have hk : 0 < (G.card.descFactorial I.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (card_le_card hi))
  have he : 0 < (I.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hh := terminal G I hg hi
  rw [cliqueCompletion G I hg hi hs,mul_one] at hh
  have heq := (eq_div_iff hp.ne').mpr hh
  apply le_of_mul_le_mul_left _ he
  rw [terminal_on_fiber G I hi (ratio G)]
  change _ ≤ _ * likelihood G I
  rw [heq]
  have ht (t) (h : t ∈ Ioc I.card G.card) : 0 < t ∧ I.card ≤ t ∧ t ≤ G.card :=
    ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).1.le,(mem_Ioc.mp h).2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (prefix_bound hg hr hi hc _ ht) (by positivity))
  rw [fiberCard G I hi, ← Nat.factorial_mul_descFactorial (card_le_card hi),Nat.cast_mul,
      Nat.cast_mul]
  unfold forcedProduct
  field_simp
  exact le_rfl

/-- Disjoint prescribed terminal sets on cliques give a lower bound on the one-run probability. -/
theorem cliqueLower (G : Finset (V × V)) (d q : ℕ) (hg : simple G) (hr : regular G d)
    (hc : q+3 ≤ G.card) (A : Finset (Finset (V × V)))
    (ha : ∀ I ∈ A, I ⊆ G ∧ I.card = q ∧ saturated G I) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card *
      ((Nat.factorial (2*q) : ℝ) / (2^q * G.card.descFactorial q)) *
      (∑ I ∈ A, forcedProduct G I d / degreeWeight (degree I)) ≤ finish G G := by
  have hdisj : (↑A : Set _).PairwiseDisjoint (fiber G) := by
    intro I hi J hj hne
    apply disjoint_left.mpr
    intro π hπ hπ'
    rw [mem_fiber,(ha I hi).2.1] at hπ
    rw [mem_fiber,(ha J hj).2.1] at hπ'
    exact hne (hπ.symm.trans hπ')
  rw [fullOrder G d hg hr,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (pairings_pos _).le)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  change _ ≤ orderSum (fun S _ => ratio G S) G
  rw [orderRanks G G.card rfl (ratio G),mul_sum,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (A.biUnion (fiber G))) ?_)
  · rw [sum_biUnion hdisj]
    refine sum_le_sum (fun I hi => ?_)
    obtain ⟨hI,hq,hs⟩ := ha I hi
    rw [← hq]
    exact clique_fiber_bound hg hr hI (by omega) hs
  · intro π _ _
    refine prod_nonneg (fun t ht => ?_)
    have hn : 0 < (residualSet π t).card := by
      rw [residual_card π (mem_Ioc.mp ht).2]
      exact (mem_Ioc.mp ht).1
    exact div_nonneg (pairCount_pos hn).le
      (available_pos hg (residual_subset π t) (card_pos.mp hn)).le


end EdgeOrders
