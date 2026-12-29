module

public import EdgeOrders.Clique

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

private theorem descending_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

private theorem descending_step (a k : ℕ) :
    (a.descFactorial (k+1) : ℝ) = (a-k:ℝ) * (a.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases h : k ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero,mul_zero,mul_zero]

private theorem avoidance_step {m q t k : ℕ} (hq : q ≤ t) (ht : t ≤ m) (hm : q+k+1 ≤ m) :
    0 ≤ survival m q t k - survival m q t (k+1) ∧
    survival m q t k - survival m q t (k+1) ≤ (t:ℝ) / m := by
  rcases eq_or_lt_of_le hq with h|h
  · subst t
    have ha (i : ℕ) (hi : i ≤ m-q) : survival m q q i = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hi).ne')
    rw [ha _ (by omega),ha _ (by omega),sub_self]
    exact ⟨le_rfl,by positivity⟩
  have hs {a : ℕ} (ha : k ≤ a) : 0 < (a.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ha)
  have hu : 0 ≤ ((t:ℝ)-q)/((m:ℝ)-q) := by
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
      (sub_nonneg.mpr (by exact_mod_cast h.le.trans ht))
  have hm' : (q:ℝ) < m := by exact_mod_cast h.trans_le ht
  have hu' : ((t:ℝ)-q)/((m:ℝ)-q) ≤ (t:ℝ)/m := by
    rw [div_le_div_iff₀ (sub_pos.mpr hm') (by linarith [(Nat.cast_nonneg (α:=ℝ) q)])]
    nlinarith [(show (t:ℝ) ≤ m by exact_mod_cast ht),Nat.cast_nonneg (α:=ℝ) q]
  have h₁ := hs (a:=m-q-1) (by omega)
  have h₂ := hs (a:=m-q) (by omega)
  have h₃ : 0 < ((m-q : ℕ):ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < m-q by omega))
  have hd : ((m-q).descFactorial (k+1) : ℝ) =
      ((m:ℝ)-q) * ((m-q-1).descFactorial k : ℝ) := by
    rw [← Nat.cast_sub (h.le.trans ht),← Nat.cast_mul]
    have ha : m-q = m-q-1+1 := by omega
    exact_mod_cast (show (m-q).descFactorial (k+1) = (m-q)*(m-q-1).descFactorial k by
      nth_rw 1 [ha]
      rw [Nat.succ_descFactorial_succ,← ha])
  rw [descending_step] at hd
  have hc : ((m-t).descFactorial k : ℝ) / ((m-q-1).descFactorial k : ℝ) ≤ 1 :=
    (div_le_one h₁).mpr (Nat.cast_le.mpr (descending_mono (by omega) k))
  have he : survival m q t k - survival m q t (k+1) =
       ((t:ℝ)-q)/((m:ℝ)-q) * (((m-t).descFactorial k : ℝ) / ((m-q-1).descFactorial k : ℝ)) := by
    unfold survival
    rw [descending_step,descending_step]
    field_simp
    rw [Nat.cast_sub ht,Nat.cast_sub (h.le.trans ht)] at *
    linear_combination -((t:ℝ)-q) * (↑((m-t).descFactorial k) : ℝ) * hd
  rw [he]
  exact ⟨mul_nonneg hu (by positivity), (mul_le_of_le_one_right hu hc).trans hu'⟩

/-- Bound the loss when an additional marked site must avoid the new live ranks. -/
theorem avoidanceBounds (m q t : ℕ) (hq : q ≤ t) (ht : t ≤ m) (hm : q+3 ≤ m) :
    0 ≤ survival m q t 3 ∧ survival m q t 3 ≤ 1 ∧
    1 - survival m q t 3 ≤ 3 * (t:ℝ) / m ∧
    0 ≤ survival m q t 2 - survival m q t 3 ∧
    survival m q t 2 - survival m q t 3 ≤ (t:ℝ) / m := by
  have h0 := avoidance_step (k:=0) hq ht (by omega)
  have h1 := avoidance_step (k:=1) hq ht (by omega)
  have h2 := avoidance_step (k:=2) hq ht (by omega)
  have h : survival m q t 0 = 1 := by simp [survival]
  refine ⟨by unfold survival; positivity,by linarith,?_,h2⟩
  rw [mul_div_assoc]
  linarith

private def frequency (r : ℕ) : ℝ := ((r:ℝ)-1)/(2*(r:ℝ)-1)

private theorem frequency_bounds {q t : ℕ} (hq : 1 ≤ q) (ht : q ≤ t) :
    0 ≤ frequency q ∧ frequency q ≤ frequency t ∧ frequency t ≤ 1/2 := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h' : (q:ℝ) ≤ t := by exact_mod_cast ht
  unfold frequency
  refine ⟨div_nonneg (by linarith) (by linarith),?_,?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

private def base (m d t : ℕ) : ℝ :=
  ((d:ℝ)-1) / ((m:ℝ)-1) + ((d:ℝ)-1)^2 * (m-t:ℝ) / ((m-1:ℝ)*(m-2:ℝ))

private theorem ratio_eq {m d t : ℕ} (ht : 1 ≤ t) :
    meanRatio m d t = frequency t * base m d t := by
  have h : (0:ℝ) < t := Nat.cast_pos.mpr ht
  unfold meanRatio deficitMean pairCount
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (frequency t * base m d t) * ((t:ℝ) * (t:ℝ)⁻¹) := by
      unfold frequency base
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ h.ne',mul_one]

/-- The uniform forbidden proportion and the cost of changing the time of its mean. -/
theorem ratioBounds (m d q t : ℕ) (hd : 1 ≤ d) (hm : 4 ≤ m) (hs : d^2 ≤ m)
    (hq : 1 ≤ q) (hqt : q ≤ t) (ht : t ≤ m) :
    0 ≤ meanRatio m d t ∧ meanRatio m d t ≤ ((d:ℝ)-1)*d/(2*(m-1:ℝ)) ∧
    meanRatio m d q - meanRatio m d t ≤ 2 * (t:ℝ) / m := by
  have H : (1:ℝ) ≤ d := by exact_mod_cast hd
  have M : (4:ℝ) ≤ m := by exact_mod_cast hm
  have S : (d:ℝ)^2 ≤ m := by exact_mod_cast hs
  have T : (t:ℝ) ≤ m := by exact_mod_cast ht
  have Q : (1:ℝ) ≤ q := by exact_mod_cast hq
  have QT : (q:ℝ) ≤ t := by exact_mod_cast hqt
  have h₁ : 0 < (m:ℝ)-1 := by linarith
  have h₂ : 0 < (m:ℝ)-2 := by linarith
  have hm' : 0 < (m:ℝ) := by linarith
  have hb : 0 ≤ base m d t := by
    exact add_nonneg (div_nonneg (by linarith) h₁.le)
      (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))
  obtain ⟨hf,hf',hft⟩ := frequency_bounds hq hqt
  rw [ratio_eq (hq.trans hqt),ratio_eq hq]
  refine ⟨mul_nonneg (hf.trans hf') hb,?_,?_⟩
  · by_cases h : t = 1
    · subst t
      simp [frequency]
      exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    have h' : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    apply (mul_le_mul_of_nonneg_right hft hb).trans
    unfold base
    field_simp
    nlinarith [mul_nonneg (sq_nonneg ((d:ℝ)-1)) (sub_nonneg.mpr h')]
  · have hdiff : base m d q - base m d t ≤ 4 * (t:ℝ) / m := by
      have hdd : ((d:ℝ)-1)^2 ≤ m := by nlinarith
      have hmm : (m:ℝ)^2 ≤ 4*((m:ℝ)-1)*((m:ℝ)-2) := by nlinarith
      unfold base
      field_simp
      calc
        _ = ((d:ℝ)-1)^2 * (t-q:ℝ) * m := by ring
        _ ≤ (m:ℝ) * t * m := by gcongr; linarith
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hmm (Nat.cast_nonneg (α:=ℝ) t)]
    have hx := mul_le_mul_of_nonneg_left hdiff hf
    have hy := mul_le_mul_of_nonneg_right (hf'.trans hft) (show 0 ≤ 4 * (t:ℝ) / m by positivity)
    have hz := mul_le_mul_of_nonneg_right hf' hb
    linear_combination hx + hy + hz


variable {V : Type} [LinearOrder V] [Fintype V]

private theorem loops_nonneg (I : Finset (V × V)) : 0 ≤ loopCount I := by
  refine sum_nonneg (fun v _ => ?_)
  rcases Nat.eq_zero_or_pos (degree I v) with h|h
  · simp [h]
  · exact div_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Nat.one_le_cast.mpr h))) (by norm_num)

/-- Control the conditional number of admissible pairs outside a prescribed terminal set. -/
theorem prefixEstimate (G I : Finset (V × V)) (d t : ℕ) (hg : simple G)
    (hi : I ⊆ G) (hd : 2 ≤ d) (hs : d^2 ≤ G.card)
    (hq : 1 ≤ I.card) (hc : I.card+3 ≤ G.card) (hqt : I.card ≤ t) (ht : t ≤ G.card) :
    pairCount t - forcedMean G I d t ≤
      (pairCount t - pairCount I.card) * (1 - meanRatio G.card d t) + available G I +
        (5 * pairCount I.card + 2 * d * loopCount I) * (t:ℝ) / G.card := by
  let m := G.card
  let q := I.card
  let z := meanRatio m d
  let a := survival m q t 2 - survival m q t 3
  let b := survival m q t 3
  let p := (t:ℝ)/m
  have H : (2:ℝ) ≤ d := by exact_mod_cast hd
  have M : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ G.card by omega)
  have Q : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < pairCount q := pairCount_pos hq
  have ht' : 0 < pairCount t := pairCount_pos (hq.trans hqt)
  have hz (r : ℕ) (hr : 0 < pairCount r) : deficitMean m d r = pairCount r * z r :=
    (mul_div_cancel₀ _ hr.ne').symm
  have hp : 0 ≤ p := by unfold p; positivity
  have htq := ratioBounds m d q t (by omega) (by unfold m; omega) hs hq hqt ht
  have hz0 : 0 ≤ z q := (ratioBounds m d q q (by omega)
    (by unfold m; omega) hs hq le_rfl (hqt.trans ht)).1
  have hzt : z q - z t ≤ 2*p := by
    unfold p
    rw [← mul_div_assoc]
    exact htq.2.2
  obtain ⟨_,hb,hb',ha,ha'⟩ := avoidanceBounds m q t hqt ht hc
  have hill : 0 ≤ (2*d-3:ℝ) := by linarith
  have ha₀ : 0 ≤ loopMean m d q := by
    unfold loopMean
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith))
      (by linarith)
  have hdis : (2*d-3:ℝ)*a*(loopCount I-loopMean m d q) ≤ 2*d*p*loopCount I := by
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ ha₀) (mul_nonneg hill ha)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ha' ha (by positivity)) (loops_nonneg I)
  have hpart : available G I + blocked G I = pairCount q := pairPartition G I hg hi
  have hnear : blocked G I ≤ pairCount q := by
    have h : 0 ≤ available G I := sum_nonneg (fun e _ => ways_nonneg _ _)
    linarith
  have hgap : (1-b) * blocked G I ≤ 3*p*pairCount q := by
    have hr : 1-b ≤ 3*p := by unfold p; rw [← mul_div_assoc]; exact hb'
    exact (mul_le_mul_of_nonneg_left hnear (sub_nonneg.mpr hb)).trans
      (mul_le_mul_of_nonneg_right hr hq'.le)
  have hz' : b * (pairCount q * z q) ≤ pairCount q * z q :=
    mul_le_of_le_one_left (mul_nonneg hq'.le hz0) hb
  have hmean : forcedMean G I d t =
      pairCount t * z t + b*(blocked G I - pairCount q * z q) -
      (2*d-3:ℝ)*a*(loopCount I-loopMean m d q) := by
    unfold forcedMean
    rw [← hz q hq',← hz t ht']
  rw [hmean,mul_div_assoc]
  change _ ≤ (pairCount t-pairCount q) * (1-z t) + available G I +
      (5 * pairCount q + 2 * d * loopCount I) * p
  linear_combination hgap + hz' + hdis + pairCount q * hzt - hpart


/-- An exterior edge contributes at most the new endpoint pairs to the available count. -/
theorem boundaryPairs (G I : Finset (V × V)) (e : V × V)
    (hg : simple G) (hi : I ⊆ G) (hc : saturated G I) (he : e ∈ G \ I)
    (hz : ways I e = 0) :
    available G (insert e I) ≤ pairCount (I.card+1) - pairCount I.card +
      ∑ f ∈ I, ways I f := by
  rw [available_clique hg hi hc]
  have h := pairPartition G _ hg (insert_subset (mem_sdiff.mp he).1 hi)
  rw [card_insert_of_notMem (mem_sdiff.mp he).2] at h
  linarith [blocked_mono_insert hg he hz,pairPartition G I hg hi]


private theorem singular_formula (q m : ℕ) (h : q ≤ m) :
    singularProduct q m =
      ((2*q).choose q : ℝ) * (m.factorial : ℝ)^2 /
        ((m-q).factorial * ((m+q).factorial : ℝ)) := by
  induction m, h using Nat.le_induction with
  | base =>
    have hc := Nat.choose_mul_factorial_mul_factorial (n:=2*q) (k:=q) (by omega)
    rw [show 2*q-q=q by omega,two_mul] at hc
    have hc' : ((q+q).choose q : ℝ) * (q.factorial:ℝ) * q.factorial = (q+q).factorial := by
      exact_mod_cast hc
    simp only [singularProduct,Ioc_self, prod_empty, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one,one_mul, two_mul]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    linear_combination -hc'
  | succ m h ih =>
    have h1 : 0 < (m+1:ℝ) := by positivity
    have h2 : 0 < (m-q+1:ℝ) := by
      have h' : (q:ℝ) ≤ m := by exact_mod_cast h
      linarith
    have h3 : 0 < (m+q+1:ℝ) := by positivity
    have hb : 0 < 1-((q:ℝ)/(m+1))^2 := by
      rw [sub_pos,div_pow,div_lt_one (by positivity)]
      have h' : (q:ℝ) ≤ m := by exact_mod_cast h
      nlinarith
    have hn : 0 < (m+1:ℝ)^2 - (q:ℝ)^2 := by
      have h' : (q:ℝ) ≤ m := by exact_mod_cast h
      nlinarith
    unfold singularProduct at *
    rw [prod_Ioc_succ_top h, ih,show m+1-q=m-q+1 by omega,
      show m+1+q=m+q+1 by omega,Nat.factorial_succ,Nat.factorial_succ (m-q),
      Nat.factorial_succ (m+q),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_add (m-q) 1, Nat.cast_sub h]
    push_cast
    field_simp
    ring

/-- The singular product on the earlier ranks has exact exponential rate four. -/
theorem singularFactor (q m : ℕ) (h : q ≤ m) :
    singularProduct q m =
      ((2*q).choose q : ℝ) * (m.factorial : ℝ)^2 /
        ((m-q).factorial * ((m+q).factorial : ℝ)) ∧
    singularProduct q m ≤ (4:ℝ)^q := by
  have hb (n : ℕ) : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨singular_formula q m h,?_⟩
  have hd := descending_mono (Nat.le_add_right m q) q
  have h₁ := Nat.factorial_mul_descFactorial h
  have h₂ := Nat.factorial_mul_descFactorial (Nat.le_add_left q m)
  rw [Nat.add_sub_cancel] at h₂
  have hfac : m.factorial ^ 2 ≤ (m-q).factorial * (m+q).factorial := by
    calc
      _ = (m-q).factorial * m.factorial * m.descFactorial q := by
        rw [mul_right_comm,h₁,sq]
      _ ≤ (m-q).factorial * m.factorial * (m+q).descFactorial q :=
        Nat.mul_le_mul_left _ hd
      _ = _ := by rw [mul_assoc,h₂]
  have hc : (2*q).choose q ≤ 4^q := by
    apply (Nat.choose_le_two_pow (2*q) q).trans_eq
    rw [pow_mul]
    norm_num
  rw [singular_formula q m h,div_le_iff₀ (mul_pos (hb _) (hb _))]
  exact_mod_cast Nat.mul_le_mul hc hfac


end EdgeOrders
