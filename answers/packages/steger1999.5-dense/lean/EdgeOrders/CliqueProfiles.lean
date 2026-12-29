module

public import EdgeOrders.CliqueGain
public import EdgeOrders.LayoutCount
public import EdgeOrders.Maximal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Profiles

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G I : Finset (V × V)} {D : Finset V} {j : V → ℕ} {n d m q k : ℕ}

def inside (G : Finset (V × V)) (D : Finset V) : Finset (V × V) :=
  G.filter fun e => e.1 ∈ D ∧ e.2 ∈ D

omit [Fintype V] in
theorem outside_count (hg : simple G) (hc : D.card = d) (hm : G.card = m) (hd : d^2 ≤ m) :
    m ≤ 2*(G \ inside G D).card := by
  let Q := inside G D
  have hh : Q ⊆ G := filter_subset _ _
  have ha : Q ∪ Q.image Prod.swap ⊆ D ×ˢ D := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_product.mpr (mem_filter.mp h).2
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_product.mpr (mem_filter.mp ha).2.symm
  have hs : Disjoint Q (Q.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (hg a (hh ha)).not_ge (hg _ (hh he)).le
  have hr := card_le_card ha
  rw [card_product,hc,← sq,card_union_of_disjoint hs,
    card_image_of_injective _ Prod.swap_injective] at hr
  change m ≤ 2*(G \ Q).card
  rw [card_sdiff_of_subset hh,hm]
  omega

theorem inside_all (hs : cliqueOn G D) (hl : localized D j)
    (hi : I ∈ realizations j) (hj : ∑ v, j v = 2*q) :
    I ⊆ inside G D ∧ I ⊆ G ∧ I.card = q ∧ saturated G I ∧ degree I = j ∧
    ∀ e ∈ G \ inside G D, e ∈ G \ I ∧ ways I e = 0 := by
  obtain ⟨hs',hj'⟩ := (mem_filter.mp hi).2
  have hv (v : V) (h : 0 < degree I v) : v ∈ D := by
    by_contra hn
    rw [hj',hl v hn] at h
    exact Nat.lt_irrefl _ h
  have ht : saturated G I := fun e he ha hb => hs e he (hv _ ha) (hv _ hb)
  have hh : I ⊆ inside G D := by
    intro e he
    have h1 := degree_positive he e.1 (.inl rfl)
    have h2 := degree_positive he e.2 (.inr rfl)
    exact mem_filter.mpr ⟨ht e (hs' e he) h1 h2, hv _ h1, hv _ h2⟩
  refine ⟨hh,hh.trans (filter_subset _ _),?_,ht,hj',?_⟩
  · have h := degree_sum hs'
    rw [hj',hj] at h
    omega
  intro e he
  obtain ⟨he,hex⟩ := mem_sdiff.mp he
  refine ⟨mem_sdiff.mpr ⟨he,fun h => hex (hh h)⟩,?_⟩
  by_cases h : 0 < degree I e.1
  · have h' : degree I e.2 = 0 := Nat.eq_zero_of_not_pos
      (fun h' => hex (mem_filter.mpr ⟨he,hv _ h,hv _ h'⟩))
    simp [ways,h']
  simp [ways,Nat.eq_zero_of_not_pos h]

private theorem normalize {κ : Type} (S : Finset κ) (P : κ → ℝ)
    (r : ℕ) (L w c : ℝ) (hL : 0 ≤ L) (hw : 0 < w) (hc : 0 ≤ c)
    (hm : 0 < m) (hq : q+r ≤ m) (hs : (m:ℝ)^r ≤ c*S.card)
    (h : ∀ x ∈ S, L ≤ cliqueValue n d m q (P x)) :
    L/(pairings q*w) ≤ c*regularScale n d m *
      ((Nat.factorial (2*q):ℝ) / (2^q*m.descFactorial (q+r)*w) * ∑ x ∈ S, P x) := by
  have hp := pairings_pos q
  have hd : 0 < (m.descFactorial (q+r):ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hq)
  have ht : (m.descFactorial (q+r):ℝ) ≤ (m:ℝ)^q * (m:ℝ)^r := by
    rw [← pow_add]
    exact_mod_cast Nat.descFactorial_le_pow m (q+r)
  have hb : (m.descFactorial (q+r):ℝ) * L ≤
      (m:ℝ)^q * (c * ∑ x ∈ S, cliqueValue n d m q (P x)) := by
    refine (mul_le_mul_of_nonneg_right ht hL).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_right hs hL).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
  simp only [cliqueValue, ← mul_sum] at hb
  field_simp at hb ⊢
  exact hb

def contribution (G Q : Finset (V × V)) (d : ℕ) (I : Finset (V × V)) : ℝ :=
  (Nat.factorial (2*I.card):ℝ) / (2^I.card * G.card.descFactorial (I.card+1) *
    degreeWeight (degree I)) * ∑ e ∈ G \ Q, boundaryProduct G (insert e I) d

theorem tilt_nonneg (n d q : ℕ) (hp : 1 ≤ q) : 0 ≤ cliqueTilt n d q := by
  have h : 0 ≤ Real.log (4*q) := Real.log_nonneg (by
    have hq : 1 ≤ (q:ℝ) := by exact_mod_cast hp
    linarith)
  unfold cliqueTilt
  positivity

private theorem aggregate (j : V → ℕ) (q b : ℕ) (M η B : ℝ)
    (hj : ∑ v, j v = 2*q) (hd : ∀ v, j v ≤ b)
    (hm : 0 < M) (hb : M + 2*b*(b+1:ℝ) ≤ 2*q) (hη : 0 ≤ η)
    (F : Finset (V × V) → ℝ)
    (hF : ∀ I ∈ realizations j, Real.exp (B - η*∑ e ∈ I, ways I e) /
      (pairings q * degreeWeight j) ≤ F I) :
    Real.exp (B - (moment j 2 + moment j 3)/(2*M) - η*(moment j 2^2/(2*M))) /
      degreeWeight j^2 ≤ ∑ I ∈ realizations j, F I := by
  have hw := degreeWeight_pos j
  have hp := pairings_pos q
  have h := weightedCount j q b M η hj hd hm hb hη
  dsimp only at h
  rw [sum_add_distrib] at h
  refine le_trans ?_ (sum_le_sum hF)
  have h₁ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ Real.exp B / (pairings q * degreeWeight j) by positivity)
  refine le_trans (le_of_eq ?_) (h₁.trans_eq ?_)
  · rw [show B - (moment j 2 + moment j 3)/(2*M) - η*(moment j 2^2/(2*M)) =
        B + (-(moment j 2 + moment j 3)/(2*M) - η*(moment j 2^2/(2*M))) by ring,
      Real.exp_add]
    unfold moment
    field_simp
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem profile_bound (hg : simple G) (hr : regular G d) (hs : cliqueOn G D)
    (hc : D.card = d) (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hj : profileOk m D j) :
    Real.exp (profileRate n d m j) / degreeWeight j^2 ≤
      2 * regularScale n d m * ∑ I ∈ realizations j, contribution G (inside G D) d I := by
  let q := profileSize j
  obtain ⟨hl,hj',hp,ht,hq,hm'⟩ := hj
  rw [mul_sum]
  refine aggregate j q (univ.sup j) (margin j) (cliqueTilt n d q)
    (cliqueRate m q - cliqueLoss n d m q - boundaryLoss n d m q (moment j 2)) hj'
    (fun v => le_sup (mem_univ v)) hm' (by unfold margin q; dsimp; linarith)
    (tilt_nonneg _ _ _ hp) _ ?_
  intro I hi
  obtain ⟨_,hi',hc',hs',hj'',he⟩ := inside_all hs hl hi hj'
  have hb := outside_count hg hc hm (Grid.size_bounds hd hh (regular_size hg hr hn hm)).2
  rw [contribution,hc',hj'',hm]
  refine normalize _ _ 1 _ _ 2 (Real.exp_pos _).le (degreeWeight_pos _)
    (by norm_num) (by omega) (by omega) (by rw [pow_one]; exact_mod_cast hb) ?_
  intro e he'
  exact boundaryGain G I e n d m q (moment j 2) hg hr hi' hs' (he e he').1 (he e he').2
    hn hm hd hh hc' hp ht hq (by rw [hj'']; exact le_rfl)

def constant (D : Finset V) (k : ℕ) (v : V) : ℕ := if v ∈ D then k else 0

omit [Fintype V] in
theorem const_le (D : Finset V) (k : ℕ) (v : V) : constant D k v ≤ k := by
  unfold constant
  split <;> omega

theorem const_sum (hc : D.card = d) (hq : d*k = 2*q) :
    ∑ v, constant D k v = 2*q := by
  unfold constant
  rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul,hc,hq]

theorem const_moment (hc : D.card = d) (k r : ℕ) (hr : r ≠ 0) :
    moment (constant D k) r = d*(k:ℝ)^r := by
  simp only [moment,constant,Nat.cast_ite,Nat.cast_zero,ite_pow,zero_pow hr]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,hc]

theorem const_weight (hc : D.card = d) (k : ℕ) :
    degreeWeight (constant D k) = (k.factorial:ℝ)^d := by
  have h (v : V) : ((constant D k v).factorial:ℝ) =
      if v ∈ D then (k.factorial:ℝ) else 1 := by
    by_cases hv : v ∈ D <;> simp [constant,hv]
  simp only [degreeWeight,h]
  rw [prod_ite_mem,univ_inter,prod_const,hc]

theorem const_bound (hg : simple G) (hr : regular G d) (hs : cliqueOn G D)
    (hc : D.card = d) (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hk : 1 ≤ k) (hq : d*k = 2*q)
    (hp : 1 ≤ q) (ht : 2*q ≤ m) (hqm : q+3 ≤ m) (hb : 2*k*(k+1) ≤ q) :
    Real.exp (constantRate n d m q k) ≤
      regularScale n d m * ((Nat.factorial (2*q):ℝ) / (2^q * m.descFactorial q)) *
        ∑ I ∈ realizations (constant D k), forcedProduct G I d / degreeWeight (degree I) := by
  let j := constant D k
  have hj : ∑ v,j v = 2*q := const_sum hc hq
  let W := (q:ℝ)*k^2
  let B := cliqueRate m q - cliqueLoss n d m q - coarseLoss m q W
  have hw : 0 < W := by unfold W; positivity
  have hq' : (d:ℝ)*k = 2*q := by exact_mod_cast hq
  have hhs : (q:ℝ) + 2*k*(k+1:ℝ) ≤ 2*q := by
    have ht' : (2:ℝ)*k*(k+1:ℝ) ≤ q := by exact_mod_cast hb
    linarith
  have hw' : Real.exp (constantRate n d m q k) =
      Real.exp (B - (moment j 2 + moment j 3)/(2*q) - 0*(moment j 2^2/(2*q))) /
        degreeWeight j^2 := by
    have hm' : (moment j 2 + moment j 3)/(2*q) = (k:ℝ)+k^2 := by
      rw [const_moment hc k 2 (by norm_num), const_moment hc k 3 (by norm_num),
        div_eq_iff (by positivity), ← hq']
      ring
    rw [hm',zero_mul,sub_zero,const_weight hc k,constantRate,Real.exp_sub,
      show Real.exp (2*d*Real.log (k.factorial:ℝ)) = ((k.factorial:ℝ)^d)^2 by
        rw [mul_assoc,two_mul,Real.exp_add,Real.exp_natCast_mul, Real.exp_log (by positivity),sq]]
  rw [hw',mul_sum]
  refine aggregate j q k q 0 B hj (const_le D k) (by positivity) hhs le_rfl _ ?_
  intro I hi
  have hl : localized D j := by intro v hv; simp [j,constant,hv]
  obtain ⟨_,hi',hc',hs',hj',_⟩ := inside_all hs hl hi hj
  have hdeg (v : V) : (degree I v:ℝ) ≤ k := by
    rw [hj']
    exact_mod_cast const_le D k v
  have hi₁ : d * loopCount I ≤ 2*(q:ℝ)^2 := by
    have hh₁ : loopCount I ≤ ∑ v, (degree I v:ℝ)*k/2 := by
      refine sum_le_sum fun v _ => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hdeg v]) (by positivity)) (by norm_num)
    simp only [div_eq_mul_inv,← sum_mul, degree_sum_real (hg.sub hi'), hc'] at hh₁
    refine (mul_le_mul_of_nonneg_left hh₁ (Nat.cast_nonneg d)).trans_eq ?_
    linear_combination (q:ℝ)*hq'
  have hi₂ : ∑ e ∈ I, ways I e ≤ W := by
    calc
      _ ≤ ∑ _ ∈ I, (k:ℝ)^2 := by
        refine sum_le_sum fun e _ => ?_
        rw [ways,sq]
        exact mul_le_mul (hdeg _) (hdeg _) (by positivity) (by positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc']
  have hh₀ := coarseGain G I n d m q W hg hr hi' hs' hn hm hd hh hc' hp ht hqm hi₁ hw hi₂
  have ht₀ := normalize (univ : Finset Unit) (fun _ => forcedProduct G I d)
    0 (Real.exp B) (degreeWeight j) 1 (Real.exp_pos _).le (degreeWeight_pos _)
    zero_le_one (by omega) (by omega) (by simp) (fun _ _ => hh₀)
  simp only [Nat.add_zero,one_mul,sum_const,card_univ,Fintype.card_unit,one_smul] at ht₀
  rw [zero_mul,sub_zero,hj']
  exact ht₀.trans_eq (by ring)

end Profiles

variable {V : Type} [LinearOrder V] [Fintype V]

open Profiles

/-- Accumulate disjoint terminal events over degree profiles with varying sums. -/
theorem maximalProfiles (G : Finset (V × V)) (D : Finset V) (n d m : ℕ)
    (hg : simple G) (hr : regular G d) (hs : cliqueOn G D) (hc : D.card = d)
    (hn : Fintype.card V = n) (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n)
    (J : Finset (V → ℕ)) (hj : ∀ j ∈ J, profileOk m D j) :
    (∑ j ∈ J, Real.exp (profileRate n d m j) / degreeWeight j ^ 2) ≤
      2 * regularCount n d m * finish G G := by
  let Q := inside G D
  have hsub : Q ⊆ G := filter_subset _ _
  have hdis : (↑J : Set (V → ℕ)).PairwiseDisjoint realizations := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj =>
      h ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)
  have ha (I) (hi : I ∈ J.biUnion realizations) :
      I ⊆ Q ∧ I.card+4 ≤ G.card ∧ saturated G I := by
    obtain ⟨j,hj',hi⟩ := mem_biUnion.mp hi
    obtain ⟨hl,hj'',_,_,ht,_⟩ := hj j hj'
    obtain ⟨h₁,_,h₂,h₃,_⟩ := inside_all hs hl hi hj''
    exact ⟨h₁, by rw [h₂,hm]; exact ht,h₃⟩
  have h := maximalLower G Q d hg hr hsub (J.biUnion realizations) ha
  have hnr : 0 ≤ regularCount n d m := by unfold regularCount; positivity
  have hb : 2*regularScale n d m * ∑ I ∈ J.biUnion realizations, contribution G Q d I ≤
      2*regularCount n d m * finish G G := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
    change _ = 2*regularCount n d m * ((d.factorial:ℝ)^Fintype.card V / pairings G.card *
      ∑ I ∈ J.biUnion realizations, contribution G Q d I)
    rw [hn,hm,regularScale]
    ring
  refine le_trans ?_ hb
  rw [sum_biUnion hdis, mul_sum]
  exact sum_le_sum fun j h => profile_bound hg hr hs hc hn hm hd hh (hj j h)

/-- A lower bound from residual graphs with one prescribed degree on the clique. -/
theorem constantProfile (G : Finset (V × V)) (D : Finset V) (n d m q k : ℕ)
    (hg : simple G) (hr : regular G d) (hs : cliqueOn G D) (hc : D.card = d)
    (hn : Fintype.card V = n) (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n)
    (hk : 1 ≤ k) (hk' : 8*k ≤ d) (hq : d*k = 2*q) :
    Real.exp (constantRate n d m q k) ≤ regularCount n d m * finish G G := by
  have he := regular_size hg hr hn hm
  have hmd := (Grid.size_bounds hd hh he).2
  have ht : 2*q ≤ m := by nlinarith
  have hp : 1 ≤ q := by nlinarith
  have hqm : q+3 ≤ m := by nlinarith
  have hb : 2*k*(k+1) ≤ q := by nlinarith
  let j := constant D k
  have ha (I) (hi : I ∈ realizations j) : I ⊆ G ∧ I.card = q ∧ saturated G I := by
    have hl : localized D j := by intro v hv; simp [j,constant,hv]
    obtain ⟨_,h₁,h₂,h₃,_⟩ := inside_all hs hl hi (const_sum hc hq)
    exact ⟨h₁,h₂,h₃⟩
  have h := cliqueLower G d q hg hr (by omega) (realizations j) ha
  have hnr : 0 ≤ regularCount n d m := by unfold regularCount; positivity
  refine (const_bound hg hr hs hc hn hm hd hh hk hq hp ht hqm hb).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hnr)
  rw [hn,hm,regularScale]
  unfold j
  ring

end EdgeOrders
