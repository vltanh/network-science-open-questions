module

public import EdgeOrders.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem eligible_sum (G : Finset (V × V)) (hg : simple G) :
    (∑ e ∈ eligible (∅ : Finset (V × V)), ways G e) ≤ pairCount G.card := by
  have h := pairPartition G G hg (Subset.refl _)
  rw [← h]
  have hn : 0 ≤ blocked G G := by
    simp [blocked]
    refine sum_nonneg fun v _ => ?_
    by_cases h0 : degree G v = 0
    · simp [h0]
    have hc : 1 ≤ (degree G v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc)) (by norm_num)
  simpa [available] using le_add_of_nonneg_right (a := available G G) hn

private theorem sum_containing (T : Finset (Finset (V × V))) (q : ℕ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q) :
    (∑ e ∈ eligible (∅ : Finset (V × V)), ((T.filter (fun G => e ∈ G)).card : ℝ)) =
      (T.card : ℝ) * q := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ T, (q : ℝ) := by
      refine sum_congr rfl fun G hG => ?_
      obtain ⟨hg,hq⟩ := h G hG
      have he : G ⊆ eligible (∅ : Finset (V × V)) := fun e he =>
        (eligible_mem _ _).mpr ⟨hg e he, notMem_empty e⟩
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr he]
      simp [hq]
    _ = _ := by simp

omit [Fintype V] in
private theorem erase_card (U : Finset (Finset (V × V))) (e : V × V)
    (he : ∀ G ∈ U, e ∈ G) :
    (U.image (fun G => G.erase e)).card = U.card := by
  refine card_image_of_injOn ?_
  intro G hG K hK heq
  have hf := congrArg (insert e) heq
  simpa [he G hG, he K hK] using hf

private theorem erase_bound (q : ℕ) (T : Finset (Finset (V × V))) (j : V → ℕ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q+1 ∧ degree G = j)
    (ih : ∀ (U : Finset (Finset (V × V))) (r : V → ℕ),
      (∀ G ∈ U, simple G ∧ G.card = q ∧ degree G = r) →
      (U.card : ℝ) * degreeWeight r ≤ pairings q)
    (R : Finset (V × V)) (hj : degree R = j) (e : V × V) :
    ((T.filter (fun G => e ∈ G)).card : ℝ) * degreeWeight j ≤ ways R e * pairings q := by
  let U := T.filter (fun G => e ∈ G)
  change (U.card : ℝ) * degreeWeight j ≤ _
  rcases U.eq_empty_or_nonempty with h0|⟨G,hG⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (ways_nonneg _ _) (pairings_pos _).le
  let j' (v : V) := j v - (if e.1 = v ∨ e.2 = v then 1 else 0)
  have he (K) (hk : K ∈ U) := (mem_filter.mp hk).2
  have hu (K) (hk : K ∈ U) := h K (mem_filter.mp hk).1
  have hd (K) (hk : K ∈ U) : degree (K.erase e) = j' := by
    funext v
    have hv := degree_erase (he K hk) v
    rw [(hu K hk).2.2] at hv
    exact Nat.eq_sub_of_add_eq hv
  have hw : degreeWeight j = ways R e * degreeWeight j' := by
    have ht := degreeWeight_erase (hu G hG).1 (he G hG)
    unfold ways at ht ⊢
    rw [(hu G hG).2.2, hd G hG] at ht
    rw [hj]
    exact ht
  have hb := ih (U.image (fun K => K.erase e)) j' (by
    intro K hk
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
    exact ⟨(hu A hA).1.sub (erase_subset _ _),
      by rw [card_erase_of_mem (he A hA), (hu A hA).2.1, Nat.add_sub_cancel], hd A hA⟩)
  rw [erase_card U e he] at hb
  rw [hw, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (ways_nonneg _ _)

/-- The pairing upper bound for a family with prescribed vertex degrees. -/
theorem degreeBound (T : Finset (Finset (V × V))) (j : V → ℕ) (q : ℕ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q ∧ degree G = j) :
    (T.card : ℝ) * degreeWeight j ≤ pairings q := by
  induction q generalizing T j with
  | zero =>
    have ht : T ⊆ {∅} := by
      intro G hg
      exact mem_singleton.mpr (card_eq_zero.mp (h G hg).2.1)
    rcases T.eq_empty_or_nonempty with h0|⟨G,hG⟩
    · simp [h0, pairings]
    have hh : G = ∅ := mem_singleton.mp (ht hG)
    have hj := (h G hG).2.2
    have hs := Subset.antisymm ht (singleton_subset_iff.mpr (hh ▸ hG))
    simp [hs, ← hj, hh, degreeWeight, degree, incident, pairings]
  | succ q ih =>
    rcases T.eq_empty_or_nonempty with h0|⟨R,hR⟩
    · simp [h0, (pairings_pos _).le]
    obtain ⟨hr,hc,hj⟩ := h R hR
    have hc' := sum_containing T (q+1) (fun G hG => ⟨(h G hG).1,(h G hG).2.1⟩)
    have hpair := eligible_sum R hr
    rw [hc] at hpair
    have hrec : pairings (q+1) = pairings q * (2 * (q : ℝ) + 1) := by
      unfold pairings
      rw [prod_range_succ]
    apply le_of_mul_le_mul_right _ (show 0 < ((q+1 : ℕ) : ℝ) by positivity)
    calc
      _ = ∑ e ∈ eligible (∅ : Finset (V × V)),
            ((T.filter (fun G => e ∈ G)).card : ℝ) * degreeWeight j := by
        rw [← sum_mul, hc', mul_right_comm]
      _ ≤ ∑ e ∈ eligible (∅ : Finset (V × V)), ways R e * pairings q :=
        sum_le_sum fun e _ => erase_bound q T j h ih R hj e
      _ ≤ pairCount (q+1) * pairings q := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hpair (pairings_pos _).le
      _ = _ := by rw [hrec]; unfold pairCount; push_cast; ring

/-- Degree generating function bound with a separate parameter at each vertex. -/
theorem generating (T : Finset (Finset (V × V))) (q : ℕ) (z : V → ℝ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q) (hz : ∀ v, 0 < z v) :
    (∑ G ∈ T, (∏ v, z v ^ degree G v) / degreeWeight (degree G)) ≤
      pairings q * ∏ v, degreeSeries q (z v) := by
  let profile (G : Finset (V × V)) (v : V) : Fin (q+1) :=
    ⟨min (degree G v) q, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hd (G : Finset (V × V)) (hg : G ∈ T) (v : V) :
      (profile G v).val = degree G v := by
    exact min_eq_left ((degree_le_card G v).trans_eq (h G hg).2)
  unfold degreeSeries
  rw [← sum_fiberwise T profile, Fintype.prod_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  let j : V → ℕ := fun v => (b v).val
  let U := T.filter (fun G => profile G = b)
  have hj : ∀ G ∈ U, degree G = j := by
    intro G hG
    obtain ⟨ht,hp⟩ := mem_filter.mp hG
    funext v
    rw [← hd G ht, hp]
  have hb := degreeBound U j q (fun G hG =>
    ⟨(h G (mem_filter.mp hG).1).1, (h G (mem_filter.mp hG).1).2, hj G hG⟩)
  have hw := degreeWeight_pos j
  let w := ∏ v, z v ^ j v
  have hw₀ : 0 < w := prod_pos fun i _ => pow_pos (hz i) _
  calc
    _ = ∑ _ ∈ U, w / degreeWeight j := by
      refine sum_congr rfl fun G hG => ?_
      rw [hj G hG]
    _ = (U.card : ℝ) * degreeWeight j * (w / degreeWeight j ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ pairings q * (w / degreeWeight j ^ 2) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      rw [prod_div_distrib, prod_pow]
      rfl

end EdgeOrders
