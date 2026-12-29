module

public import EdgeOrders.GainCost

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V]

variable {G I : Finset (V × V)} {n d m q t : ℕ}

theorem regular_size (hg : simple G) (hr : regular G d)
    (hn : Fintype.card V = n) (hm : G.card = m) : n*d = 2*m := by
  simpa [hr _,hm,hn] using degree_sum hg

theorem forced_pos (hg : simple G) (hr : regular G d)
    (hi : I ⊆ G) (hc : I.card+3 ≤ G.card)
    (ht : 0 < t) (hl : I.card ≤ t) (hu : t ≤ G.card) :
    0 < pairCount t - forcedMean G I d t := by
  rw [sub_pos,← conditionalDeficit G I d t hg hr hi hc hl hu,conditioned,
    div_lt_iff₀ (Nat.cast_pos.mpr (fiber_pos hi)),mul_comm]
  have h (π : Fin G.card ≃ ↥G) : blocked G (residualSet π t) < pairCount t := by
    have hs := residual_subset π t
    have hn := card_pos.mp (ht.trans_eq (residual_card π hu).symm)
    have hh := pairPartition G _ hg hs
    rw [residual_card π hu] at hh
    linarith only [hh,available_pos hg hs hn]
  exact (sum_lt_sum_of_nonempty (card_pos.mp (fiber_pos hi)) (fun π _ => h π)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

private theorem boundary_loops {e : V × V} {U : ℝ} (hg : simple G) (he : e ∈ G \ I)
    (hq : I.card = q) (hu : ∑ v, (degree I v:ℝ)^2 ≤ U) :
    loopCount (insert e I) ≤ U+2*q := by
  have hh : loopCount I ≤ U := by
    refine (sum_le_sum (fun v _ => ?_)).trans hu
    have := Nat.cast_nonneg (α := ℝ) (degree I v)
    nlinarith
  have h1 : (degree I e.1:ℝ) ≤ q := by exact_mod_cast (degree_le_card I e.1).trans_eq hq
  have h2 : (degree I e.2:ℝ) ≤ q := by exact_mod_cast (degree_le_card I e.2).trans_eq hq
  linarith only [hh,h1,h2,loop_insert hg he]

private theorem coarse_bound (hg : simple G) (hi : I ⊆ G) (hs : saturated G I)
    (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m)
    (hq : I.card = q) (hp : 1 ≤ q) (hc : q+3 ≤ m)
    (hu : d * loopCount I ≤ 2*(q:ℝ)^2) {W : ℝ}
    (hw : 0 < W) (hw' : ∑ e ∈ I, ways I e ≤ W) (ht : q < t) (ht' : t ≤ m) :
    pairCount t - forcedMean G I d t ≤ (pairCount t - pairCount q)*(1-meanRatio m d t)*
      (1 + Cost.coarseError m q W (t-q:ℝ)) := by
  have htq : (q:ℝ) < t := Nat.cast_lt.mpr ht
  have hh₁ := prefixEstimate G I d t hg hi hd
    (by rw [hm]; exact (Grid.size_bounds hd hh he).2)
    (by omega) (by omega) (by omega) (by omega)
  rw [hm,hq, ← available_clique hg hi hs] at hh₁
  have hh₂ : 5*pairCount q + 2*d*loopCount I ≤ 14*(q:ℝ)^2 := by
    unfold pairCount
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have h₀ := hh₁.trans (add_le_add (add_le_add le_rfl hw') (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh₂ (Nat.cast_nonneg (α:=ℝ) t)) (Nat.cast_nonneg (α:=ℝ) m)))
  have hz := Cost.time_bound hd hh he (hp.trans ht.le) ht'
  have hz' : 1 ≤ (1-meanRatio m d t)*2 := by linarith [hz.1,hz.2.1]
  have hr : (t-q:ℝ)^2 ≤ pairCount t - pairCount q := by
    rw [(Cost.count_gap hp ht).2.2.2,sq]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith [(Cost.count_gap hp ht).2.2.1,Nat.cast_nonneg (α:=ℝ) q]
  have hb := Cost.relative hd hh he hp ht ht' _ _ (14*(q:ℝ)^2) 2 _ hw.le (by positivity)
    (sq_pos_of_pos (sub_pos.mpr htq)) hr hz' h₀
  refine hb.trans_eq ?_
  simp only [Cost.coarseError,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem boundary_bound (e : V × V) {U : ℝ} (hg : simple G)
    (hi : I ⊆ G) (hs : saturated G I)
    (he : e ∈ G \ I) (hz : ways I e = 0) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (he' : n*d = 2*m) (hq : I.card = q) (hp : 1 ≤ q)
    (hc : q+4 ≤ m) (hu : ∑ v, (degree I v:ℝ)^2 ≤ U) (ht : q < t) (ht' : t ≤ m) :
    pairCount t - forcedMean G (insert e I) d t ≤ (pairCount t - pairCount q)*
      (1-meanRatio m d t)*(1 + Cost.fineError n d m q U (∑ f ∈ I, ways I f) (t-q:ℝ)) := by
  let W := ∑ f ∈ I, ways I f
  let x := (d:ℝ)/n
  let X := W + (4*q+1)*x
  let Y := 40*(q:ℝ)^2 + 2*d*(U+2*q)
  have hW : 0 ≤ W := sum_nonneg fun _ _ => ways_nonneg _ _
  have hU : 0 ≤ U := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hu
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hp
  have htq : (q:ℝ) < t := Nat.cast_lt.mpr ht
  have hc' := card_insert_of_notMem (mem_sdiff.mp he).2
  have hx := Cost.time_bound hd hh he' (hp.trans ht.le) ht'
  have h₁ := prefixEstimate G (insert e I) d t hg
    (insert_subset (mem_sdiff.mp he).1 hi) hd (by rw [hm]; exact (Grid.size_bounds hd hh he').2)
    (by omega) (by omega) (by omega) (by omega)
  rw [hc',hq,hm] at h₁
  have h₂ : pairCount (q+1)-pairCount q = 4*q+1 := by
    unfold pairCount
    push_cast
    ring
  have h₃ := boundaryPairs G I e hg hi hs he hz
  rw [hq,h₂] at h₃
  have h₄ : (pairCount t - pairCount (q+1))*(1-meanRatio m d t) + available G (insert e I) ≤
      (pairCount t - pairCount q)*(1-meanRatio m d t) + X := by
    unfold X W x
    linear_combination h₃ + (4*(q:ℝ)+1)*hx.1 - (1-meanRatio m d t)*h₂
  have h₅ : 5*pairCount (q+1) + 2*d*loopCount (insert e I) ≤ Y := by
    have hl := mul_le_mul_of_nonneg_left (boundary_loops hg he hq hu) (Nat.cast_nonneg (α:=ℝ) d)
    unfold Y pairCount
    push_cast
    nlinarith only [hl,hq',mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α:=ℝ) q)]
  have h₀ := h₁.trans (add_le_add h₄ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℝ) t)) (Nat.cast_nonneg (α:=ℝ) m)))
  have hr : (t-q:ℝ)*(4*q+(t-q:ℝ)) ≤ pairCount t - pairCount q := by
    rw [(Cost.count_gap hp ht).2.2.2]
    exact mul_le_mul_of_nonneg_left (Cost.count_gap hp ht).2.2.1 (sub_nonneg.mpr htq.le)
  have hb := Cost.relative hd hh he' hp ht ht' _ X Y _ _
    (by unfold X x; positivity) (by unfold Y; positivity)
    (mul_pos (sub_pos.mpr htq) (by linarith)) hr hx.2.2.2 h₀
  refine hb.trans_eq ?_
  unfold Cost.fineError X Y W x
  ring

/-- Conditional product at the root scale, retaining the coefficient of the interaction. -/
theorem boundaryGain (G I : Finset (V × V)) (e : V × V) (n d m q : ℕ) (U : ℝ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (he : e ∈ G \ I) (hz : ways I e = 0) (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hq : I.card = q) (hp : 1 ≤ q)
    (ht : 2*q ≤ m) (hc : q+4 ≤ m) (hu : ∑ v, (degree I v:ℝ)^2 ≤ U) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - boundaryLoss n d m q U -
      cliqueTilt n d q * ∑ e ∈ I, ways I e) ≤
        cliqueValue n d m q (boundaryProduct G (insert e I) d) := by
  have he' := regular_size hg hr hn hm
  have hi' := insert_subset (mem_sdiff.mp he).1 hi
  have hc' := card_insert_of_notMem (mem_sdiff.mp he).2
  have hU : 0 ≤ U := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hu
  have hW : 0 ≤ ∑ e ∈ I, ways I e := sum_nonneg fun _ _ => ways_nonneg _ _
  have hioc : Icc (insert e I).card G.card = Ioc q m := by
    ext t
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [boundaryProduct,hioc,sub_sub]
  refine Cost.aggregate hd hh he' hp ht (forcedMean G (insert e I) d) _ _
    (fun u h => Cost.fine_nonneg n d m q hU hW h.le)
    (Cost.fine_sum n d m q hU hW hp (by omega)) ?_
  intro t h
  obtain ⟨hl,hu'⟩ := mem_Ioc.mp h
  exact ⟨forced_pos hg hr hi' (by omega) (by omega) (by omega) (by omega),
    boundary_bound e hg hi hs he hz hm hd hh he' hq hp hc hu hl hu'⟩

/-- Conditional product using a uniform upper bound on the edge interaction. -/
theorem coarseGain (G I : Finset (V × V)) (n d m q : ℕ) (W : ℝ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hq : I.card = q) (hp : 1 ≤ q)
    (ht : 2*q ≤ m) (hc : q+3 ≤ m) (hu : d * loopCount I ≤ 2*(q:ℝ)^2)
    (hw : 0 < W) (hw' : ∑ e ∈ I, ways I e ≤ W) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - coarseLoss m q W) ≤
      cliqueValue n d m q (forcedProduct G I d) := by
  have he := regular_size hg hr hn hm
  rw [forcedProduct, hq, hm]
  refine Cost.aggregate hd hh he hp ht (forcedMean G I d) _ _
    (fun u h => Cost.coarse_nonneg m q hw.le h.le)
    (Cost.coarse_sum m q hw hp (by omega)) ?_
  intro t h
  obtain ⟨hl,hu'⟩ := mem_Ioc.mp h
  exact ⟨forced_pos hg hr hi (by omega) (by omega) (by omega) (by omega),
    coarse_bound hg hi hs hm hd hh he hq hp hc hu hw hw' hl hu'⟩

end EdgeOrders
