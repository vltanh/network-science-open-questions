module

public import Joint
public import CliquePacking.Comparison

@[expose] public section
set_option autoImplicit false
open Finset EdgeOrders RankTilt RegularOrders Filter Topology
open EdgeOrders.Profiles
open scoped Classical
noncomputable section

namespace CliqueOrders

variable {n d m : ℕ} {G I : Finset (Fin n × Fin n)} {D : Finset (Fin n)}

private def exactWeight (G : Finset (Fin n × Fin n)) (π : Fin G.card ≃ ↥G) : ℝ :=
  ∏ t ∈ Ioc 0 G.card, EdgeOrders.ratio G (residualSet π t)

private def capped (G : Finset (Fin n × Fin n)) (π : Fin G.card ≃ ↥G) (t : ℕ) : ℝ :=
  Real.exp (gain (RegularOrders.ratio G t π))

private theorem capped_prod (π : Fin G.card ≃ ↥G) :
    (∏ t ∈ Ioc 0 G.card, capped G π t) = Real.exp (exponent G 0 π) := by
  rw [exponent_formula,Real.exp_sum]
  rfl

private theorem step_bound (hg : simple G) (hr : regular G d) (π : Fin G.card ≃ ↥G)
    (t : ℕ) (ht : t ∈ Ioc 0 G.card) :
    0 ≤ capped G π t ∧ capped G π t ≤ EdgeOrders.ratio G (residualSet π t) := by
  have hs := residual_subset π t
  have hc := residual_card π (mem_Ioc.mp ht).2
  have ha := available_pos hg hs (card_pos.mp ((mem_Ioc.mp ht).1.trans_eq hc.symm))
  have hp := pairCount_pos (mem_Ioc.mp ht).1
  have he : 1 - blocked G (residualSet π t) / pairCount t =
      available G (residualSet π t) / pairCount t := by
    have hb := pairPartition G _ hg hs
    rw [hc] at hb
    field_simp
    linarith
  refine ⟨(Real.exp_pos _).le,(Real.exp_le_exp.mpr (gain_minorant G d hg hr π ht).2).trans_eq ?_⟩
  rw [he, Real.exp_neg,Real.exp_log (div_pos ha hp),inv_div,EdgeOrders.ratio,hc]

private theorem smooth_le (hg : simple G) (hr : regular G d) (π : Fin G.card ≃ ↥G) :
    Real.exp (exponent G 0 π) ≤ exactWeight G π := by
  rw [← capped_prod]
  exact prod_le_prod₀ (fun t ht => (step_bound hg hr π t ht).1)
    (fun t ht => (step_bound hg hr π t ht).2)

private theorem cubic (hg : simple G) (hi : I ⊆ G) (hs : saturated G I) :
    2*available G I ≤ moment (degree I) 3 := by
  rw [← available_clique hg hi hs,mul_sum]
  have h : simple I := fun e he => hg e (hi he)
  calc
    _ ≤ ∑ e ∈ I, ((degree I e.1:ℝ)^2 + (degree I e.2:ℝ)^2) := by
      refine sum_le_sum fun e _ => ?_
      unfold ways
      nlinarith [sq_nonneg ((degree I e.1:ℝ) - degree I e.2)]
    _ = _ := by
      rw [endpoint_sum h (fun v => (degree I v:ℝ)^2),moment]
      exact sum_congr rfl fun v _ => by ring

private theorem profile_gap {K θ z : ℝ} (hd : 2 ≤ d) (hθ : 0 < θ)
    (hk : 16*Real.exp 4*K ≤ d*θ^2)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (hc : 1 ≤ I.card) (hu : profileEnergy d θ z (degree I) ≤ K*d)
    (π : Fin G.card ≃ ↥G) (hπ : residualSet π I.card = I) :
    exactWeight G π ≤ 2*(exactWeight G π-Real.exp (exponent G 0 π)) := by
  have ht := mem_Ioc.mpr (show 0 < I.card ∧ I.card ≤ G.card from ⟨hc,card_le_card hi⟩)
  have ha := available_pos hg hi (card_pos.mp hc)
  have hh := CliquePacking.residual d θ K I.card (available G I) (by positivity)
    hθ (by exact_mod_cast hc) ha.le (by
      unfold profileEnergy at hu
      rw [degree_sum_real (show simple I from fun e he => hg e (hi he))] at hu
      linarith only [hu,cubic hg hi hs,sq_nonneg (moment (degree I) 2 - d*z)]) hk
  rw [← capped_prod]
  refine CliquePacking.clip _ _ _ I.card ht (step_bound hg hr π) ?_
  have hp := graphRatio_lt G hg ht π
  have h₁ : 0 ≤ RegularOrders.ratio G I.card π := by
    have h₀ := (sum_nonneg (fun e _ => ways_nonneg I e)).trans (chargeBudget G I d hr hi).1
    rw [RegularOrders.ratio,hπ]
    exact div_nonneg h₀ (pairCount_pos hc).le
  have h₂ : capped G π I.card ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr ((gainBounds _ h₁ hp).2.2.trans (by linarith))
  rw [hπ,EdgeOrders.ratio,le_div_iff₀ ha]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) ha.le).trans hh

private def excess (G Q : Finset (Fin n × Fin n)) (π : Fin G.card ≃ ↥G) : ℝ :=
  if residualSet π 1 ⊆ Q then 2*(exactWeight G π-Real.exp (exponent G 0 π)) else 0

/- Boundary evaluation adapted from EdgeOrders.Maximal. Only the excess on
   orders ending inside Q is available to pay for this boundary. -/
private theorem pay {e : Fin n × Fin n} {Q : Finset (Fin n × Fin n)}
    {K θ z : ℝ} (hd : 2 ≤ d) (hθ : 0 < θ) (hk : 16*Real.exp 4*K ≤ d*θ^2)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hq : I ⊆ Q)
    (hc : I.card+4 ≤ G.card) (hs : saturated G I) (he : e ∈ G \ I)
    (hp : 1 ≤ I.card) (hu : profileEnergy d θ z (degree I) ≤ K*d) :
    (Nat.factorial (2*I.card) : ℝ) /
        (2^I.card * G.card.descFactorial (I.card+1) * degreeWeight (degree I)) *
        boundaryProduct G (insert e I) d * G.card.factorial ≤
      ∑ π ∈ boundary G I e, excess G Q π := by
  have h (π) (hπ : π ∈ boundary G I e) : exactWeight G π ≤ excess G Q π := by
    have h₀ := ((mem_boundary (mem_sdiff.mp he).2 π).mp hπ).1
    have h₁ : residualSet π 1 ⊆ Q := (residual_mono π hp).trans (by rw [h₀]; exact hq)
    rw [excess,ite_eq_left h₁]
    exact profile_gap hd hθ hk hg hr hi hs hp hu π h₀
  refine le_trans ?_ (sum_le_sum h)
  unfold exactWeight
  have hj := insert_subset (mem_sdiff.mp he).1 hi
  have hjc := card_insert_of_notMem (mem_sdiff.mp he).2
  have hjt := card_le_card hj
  rw [hjc] at hjt
  have hp := degreeWeight_pos (degree I)
  have hk : 0 < (G.card.descFactorial (I.card+1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hjt)
  have he' : 0 < ((I.card+1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hh := terminal G I hg hi
  rw [cliqueCompletion G I hg hi hs,mul_one] at hh
  have heq := (eq_div_iff hp.ne').mpr hh
  apply le_of_mul_le_mul_left _ he'
  rw [boundaryAverage G I e hi he (EdgeOrders.ratio G)]
  change _ ≤ _ * likelihood G I
  rw [heq]
  have ht (t) (h : t ∈ Ioc I.card G.card) : 0 < t ∧ (insert e I).card ≤ t ∧ t ≤ G.card := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (prefix_bound hg hr hj (by omega) _ ht) (by positivity))
  have hioc : Icc (I.card+1) G.card = Ioc I.card G.card := by
    ext t
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [fiberCard G (insert e I) hj, boundaryProduct, hjc, hioc,
    ← Nat.factorial_mul_descFactorial hjt, Nat.cast_mul,Nat.cast_mul]
  field_simp
  exact le_rfl

private theorem profiles {K z : ℝ} (hd : 2 ≤ d) (hz : 0 < z)
    (hk : 16*Real.exp 4*K ≤ d*degreeMean z^2) (hh : 2*d ≤ n)
    (hg : simple G) (hr : regular G d) (hm : G.card = m) (hs : cliqueOn G D) (hc : D.card = d)
    (J : Finset (Fin n → ℕ))
    (hj : ∀ j ∈ J, profileOk m D j ∧ profileEnergy d (degreeMean z) z j ≤ K*d) :
    (∑ j ∈ J, Real.exp (profileRate n d m j) / degreeWeight j ^ 2) ≤
      2 * regularScale n d m * orderMean (excess G (inside G D)) := by
  let Q := inside G D
  have hdis : (↑J : Set (Fin n → ℕ)).PairwiseDisjoint realizations := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj =>
      h ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)
  have ha (I) (hi : I ∈ J.biUnion realizations) :
      I ⊆ Q ∧ contribution G Q d I * G.card.factorial ≤
        ∑ e ∈ G \ Q, ∑ π ∈ boundary G I e, excess G Q π := by
    obtain ⟨j,hj',hi⟩ := mem_biUnion.mp hi
    obtain ⟨⟨hl,hj'',hp,_,ht,_⟩,hu⟩ := hj j hj'
    obtain ⟨h₁,hi',h₂,h₃,h₄,he⟩ := inside_all hs hl hi hj''
    refine ⟨h₁,?_⟩
    rw [contribution,mul_sum,sum_mul]
    exact sum_le_sum fun e h => pay hd (degreeMeanBounds z hz).1 hk hg hr hi' h₁
      (by rw [hm,h₂]; exact ht) h₃ (he e h).1 (by rw [h₂];exact hp) (by rw [h₄];exact hu)
  have h₀ (π) : 0 ≤ excess G Q π := by
    unfold excess
    split
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (smooth_le hg hr π))
    exact le_rfl
  have hb : (∑ I ∈ J.biUnion realizations, contribution G Q d I) ≤ orderMean (excess G Q) := by
    rw [orderMean,le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),sum_mul]
    exact (sum_le_sum fun I h => (ha I h).2).trans
      (boundary_family G Q _ (fun I h => (ha I h).1) _ h₀)
  have hscale : 0 ≤ regularScale n d m := by
    unfold regularScale regularCount
    have := pairings_pos m
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [sum_biUnion hdis,mul_sum]
  exact sum_le_sum fun j h => profile_bound hg hr hs hc (Fintype.card_fin n)
    hm hd hh (hj j h).1

private theorem combine (hd : 2 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m)
    (hx : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m) (hG : G ∈ targets n d)
    (B : Finset (Finset (Fin n))) (hb : (↑B : Set _).PairwiseDisjoint (inside G))
    (L : ℝ) (hl : ∀ D ∈ B, L ≤ regularScale n d m * orderMean (excess G (inside G D))) :
    Real.exp (-bulkError n d m) + B.card*L/2 ≤ regularCount n d m * finish G G := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have hm := target_card he hg hr
  have hm₁ : 1 ≤ G.card := by rw [hm]; have := (Grid.size_bounds hd hh he).1; omega
  have h₀ := counting_pos (show 1 ≤ d by omega) hh he
  have h₁ := pairings_pos m
  have hs : 0 < regularScale n d m := by unfold regularScale; positivity
  have hf : 0 < (G.card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let H := fun D (π : Fin G.card ≃ ↥G) => residualSet π 1 ⊆ inside G D
  have hu (D) (hd' : D ∈ B) (E) (he' : E ∈ B) π (h : H D π) (h' : H E π) : D = E := by
    by_contra hn
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (residualSet π 1).card by
      rw [residual_card π hm₁];decide)
    exact disjoint_left.mp (hb hd' he' hn) (h he) (h' he)
  have hc := CliquePacking.packing B H (exactWeight G) (fun π => Real.exp (exponent G 0 π))
    (L/regularScale n d m * G.card.factorial) (smooth_le hg hr) hu
    (fun D h => (le_div_iff₀ hf).mp ((div_le_iff₀' hs).mpr (hl D h)))
  have hh' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hf.le) hs.le
  have hbase : Real.exp (-bulkError n d m) ≤ regularScale n d m *
      ((∑ π, Real.exp (exponent G 0 π))/(G.card.factorial:ℝ)) := by
    have h := graphSmoothFloor hd hh hg hr (by rw [hm]; exact hx)
    have ha := (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log
      (show 0 < smoothMass G d 0 by
        unfold smoothMass orderMean
        rw [show regularScale n d G.card = regularScale n d m by rw [hm]]
        let _ : Nonempty (Fin G.card ≃ ↥G) :=
          ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
        exact mul_pos hs (div_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty) hf)))
    unfold smoothMass at ha
    rw [show regularScale n d G.card = regularScale n d m by rw [hm],
      show bulkError n d G.card = bulkError n d m by rw [hm]] at ha
    exact ha
  have heq : (∑ π, exactWeight G π) = likelihood G G := by
    rw [EdgeOrders.likelihood,orderRanks G _ rfl (fun S => pairCount S.card / available G S)]
    rfl
  rw [heq] at hh'
  refine (add_le_add_left hbase _).trans (le_trans (le_of_eq ?_) (hh'.trans_eq ?_))
  · field_simp
  rw [fullOrder G d hg hr,Fintype.card_fin,regularScale,
    show pairings G.card = pairings m by rw [hm]]
  ring

private theorem active {z K b t : ℝ} (hz : 0 < z) (hb : 0 < b)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (he : n*d = 2*m)
    (hk : 16*Real.exp 4*K ≤ d*degreeMean z^2)
    (hG : G ∈ targets n d) (hc : D.card = d) (hs : cliqueOn G D)
    (J : Finset (Fin n → ℕ)) (hj : ∀ j ∈ J, profileOk m D j ∧
      profileEnergy d (degreeMean z) z j ≤ K*d ∧
      t ≤ profileRate n d m j - 2*profileSize j*Real.log z)
    (hm : b*(series 0 z)^d ≤ ∑ j ∈ J, degreeMass z j) :
    Real.exp (t+d*Real.log (series 0 z)+Real.log (b/2)) ≤
      regularScale n d m * orderMean (excess G (inside G D)) := by
  obtain ⟨hg,hr⟩ := target_mem.mp hG
  have h1 (j) (h : j ∈ J) : Real.exp t * degreeMass z j ≤
      Real.exp (profileRate n d m j)/degreeWeight j^2 := by
    obtain ⟨⟨_,hj',_⟩,_,hu⟩ := hj j h
    rw [degreeMass,hj',← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg (degreeWeight j))
    have h2 := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp hu)
    rw [Real.exp_add,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul,Real.exp_natCast_mul,
      Real.exp_log hz] at h2
    exact h2
  have h2 := profiles hd hz hk hh hg hr (target_card he hg hr) hs hc J
    (fun j h => ⟨(hj j h).1,(hj j h).2.1⟩)
  have h := (mul_le_mul_of_nonneg_left hm (Real.exp_pos t).le)
  rw [mul_sum] at h
  rw [Real.exp_add,Real.exp_add, Real.exp_log (by positivity),Real.exp_natCast_mul,
    Real.exp_log (series_pos 0 hz.le)]
  linarith only [h.trans ((sum_le_sum h1).trans h2)]

/-- Packing bound with an additive smooth baseline, including the critical
logarithmic term. The external enumeration input is regularEnumeration. -/
theorem packedLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (u : ℝ) (hu : 0 < u)
    (hcrit : 3*degreeMean u = 2*Real.log (series 0 u)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
        ∀ B : Finset (Finset (Fin (n i))),
        (∀ D ∈ B, D.card = d i ∧ cliqueOn G D) →
        (↑B : Set _).PairwiseDisjoint (inside G) →
        let w := ((targets (n i) (d i)).card:ℝ)*finish G G
        a i + κ*B.card*Real.exp (degreeMean u *
          (d i - multiplier u*Real.sqrt (n i) - multiplier u^2*Real.log (d i))) ≤ w ∧
        w ≤ w/successMass (n i) (d i) := by
  have hθ := (degreeMeanBounds u hu).1
  obtain ⟨K,b,hK,hb,hT⟩ := typicalProfiles u hu
  obtain ⟨M,hM⟩ := rootProfiles n d m hn hd c hc hx K (degreeMean u) u hK hθ hu
  obtain ⟨hd₀,hD⟩ := rootData hn hd hc hx hw
  have h₀ : ∀ᶠ i in atTop, (d i:ℝ) ≤ (c+1)*Real.sqrt (n i) := by
    filter_upwards [hn.eventually_gt_atTop 0,hx.eventually_lt_const
      (show c < c+1 by linarith)] with i hi hi'
    exact (div_le_iff₀ (by positivity)).mp hi'.le
  obtain ⟨hf,hr⟩ := bulkLimit n d m hn hd (rootSmall hn h₀).2.2
  let a (i : ℕ) := ((targets (n i) (d i)).card:ℝ)/regularCount (n i) (d i) (m i) *
    Real.exp (-bulkError (n i) (d i) (m i))
  have ha : Tendsto a atTop (𝓝 1) := by
    unfold regularEnumeration at hw
    simpa only [a,neg_zero,Real.exp_zero,one_mul] using hw.mul hr.neg.rexp
  let C := Real.exp (Real.log (b/2)-M)
  have hC : 0 < C := Real.exp_pos _
  refine ⟨C/4,by positivity,a,ha,?_⟩
  filter_upwards [hD,hM 1 zero_lt_one,hf,hn.eventually_gt_atTop 0,
    hd₀.eventually_ge_atTop (16*Real.exp 4*K/degreeMean u^2)]
      with i hdata hprof hbulk hni hk
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hdata
  intro G hG B hB hdis
  refine ⟨?_,afterRestarts hG⟩
  let X := degreeMean u *
    (d i - multiplier u*Real.sqrt (n i) - multiplier u^2*Real.log (d i))
  have hl (D) (hD' : D ∈ B) :
      C * Real.exp X ≤ regularScale (n i) (d i) (m i) * orderMean (excess G (inside G D)) := by
    obtain ⟨hc',hs⟩ := hB D hD'
    obtain ⟨J,hj,hm⟩ := hT (Fin (n i)) D (d i) hc' (by omega)
    let t := -3*(d i:ℝ)/2 * windowMin (d i/Real.sqrt (n i)) u -
      u^2/(4*degreeMean u^2)*Real.log (d i) - M
    have h (j) (hj' : j ∈ J) : profileOk (m i) D j ∧
        profileEnergy (d i) (degreeMean u) u j ≤ K*d i ∧
        t ≤ profileRate (n i) (d i) (m i) j - 2*profileSize j*Real.log u := by
      obtain ⟨hl,he,hu'⟩ := hj j hj'
      have ht := hprof j he hu'
      exact ⟨ht.1 D hl,hu',ht.2.1⟩
    refine le_trans ?_ (active hu hb h₁ h₂ h₃ ((div_le_iff₀ (by positivity)).mp hk)
      hG hc' hs J h hm)
    have hd' : 0 < (d i:ℝ) := by positivity
    have hc'' : 0 < (d i:ℝ)/Real.sqrt (n i) := by positivity
    have h₁' := mul_le_mul_of_nonneg_left (window_tangent hu hc'' hcrit) hd'.le
    have h₂' : d i*(degreeMean u*(1-multiplier u/(d i/Real.sqrt (n i)))) =
        degreeMean u*(d i - multiplier u*Real.sqrt (n i)) := by
      rw [div_div_eq_mul_div]
      field_simp
    rw [h₂'] at h₁'
    unfold C X t
    rw [← Real.exp_add,Real.exp_le_exp,criticalCost hu]
    linarith only [h₁']
  have h := combine h₁ h₂ h₃ hbulk.2 hG B hdis _ hl
  refine le_trans ?_ (actualLower (by omega) h₂ h₃ G h)
  unfold a
  rw [mul_add]
  refine add_le_add le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h₄ (by positivity))
  change C/4*B.card*Real.exp X ≤ _
  exact le_of_eq (by ring)

open Circle

private theorem iterate (m d b : ℕ) (hd : 2 ≤ d) (hm : d < m)
    (hp : d%2=1 → m%2=0) (hb : b ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop),
      Fintype.card V = m + b*(d-1) ∧ (∀ u, ¬R u u) ∧ (∀ u v, R u v → R v u) ∧
      (∀ u, (neighbours R u).card = d) ∧ solid R d ∧
      ∃ f : Fin b → Fin d → V, (∀ i j x y, f i x = f j y → i = j ∧ x = y) ∧
        ∀ i x y, x ≠ y → R (f i x) (f i y) := by
  induction b with
  | zero =>
    let _ : NeZero m := ⟨by omega⟩
    exact ⟨Fin m,inferInstance,relation (m:=m) d,by simp,loopless d,Circle.symmetric d,
      ring_degree hd hm hp,ring_solid hd hp,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ b ih =>
    obtain ⟨V,iv,R,hc,hl,hs,hr,ho,f,hf,ht⟩ := ih (by omega)
    obtain ⟨a,ha⟩ : ∃ a : V, ∀ i x, f i x ≠ a := by
      by_contra! h
      have h₁ : Function.Surjective (Function.uncurry f) := by
        intro v
        obtain ⟨i,x,hx⟩ := h v
        exact ⟨(i,x),hx⟩
      have h₂ := Fintype.card_le_of_surjective _ h₁
      rw [hc,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_sub_left_distrib] at h₂
      rw [mul_one] at h₂
      omega
    let _ : Zero V := ⟨a⟩
    let e : Fin d ≃ Fan R := Fintype.equivOfCardEq (by rw [Fintype.card_fin,fan_size hr])
    let g (i : Fin (b+1)) (x : Fin d) : Expanded R :=
      Fin.cases (Sum.inl (e x)) (fun j => Sum.inr ⟨f j x,ha j x⟩) i
    refine ⟨Expanded R,inferInstance,expand R,?_,expand_loopless hl,expand_symmetric hs,
      expanded_regular (hl 0) hs hr,expanded_solid (hl 0) hs hr ho,g,?_,?_⟩
    · rw [expanded_size hr,hc,Nat.succ_mul]
      omega
    · intro i j x y h
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g] at h ⊢
      · exact h
      exact hf _ _ _ _ h
    intro i x y h
    cases i using Fin.cases
    · simpa [g,expand] using h
    · simpa [g,expand] using ht _ x y h

/-- Repeated expansion realizes disjoint cliques without lowering vertex connectivity. -/
theorem connectedFamily (n d b : ℕ) (hd : 2 ≤ d) (he : Even (n*d))
    (hm : d+b*(d-1) < n) (hb : b*d ≤ n) :
    ∃ G ∈ targets n d, robust G d ∧ ∃ B : Finset (Finset (Fin n)),
      B.card = b ∧ (∀ D ∈ B, D.card = d ∧ cliqueOn G D) ∧
        (↑B : Set (Finset (Fin n))).PairwiseDisjoint id ∧ (↑B : Set _).PairwiseDisjoint (inside G) := by
  let m := n-b*(d-1)
  have h₀ : n = m+b*(d-1) := by unfold m; omega
  have hs : d < m := by omega
  have hb₀ : b ≤ m := by
    have heq : b*d = b*(d-1)+b := by rw [← Nat.mul_succ];congr;omega
    omega
  have hp : d%2=1 → m%2=0 := by
    rw [Nat.even_mul,Nat.even_iff,Nat.even_iff] at he
    intro h
    have hv : (b*(d-1))%2 = 0 := by
      rw [Nat.mul_mod,show (d-1)%2=0 by omega,mul_zero];decide
    omega
  obtain ⟨V,iv,R,hv,hl,hsym,hr,ho,f,hf,ht⟩ := iterate m d b hd hs hp hb₀
  let e : Fin n ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hv,h₀])
  let D (i : Fin b) := univ.image fun x => e.symm (f i x)
  have unique (i j : Fin b) (u) (hu : u ∈ D i) (hu' : u ∈ D j) : i = j := by
    obtain ⟨x,_,hx⟩ := mem_image.mp hu
    obtain ⟨y,_,hy⟩ := mem_image.mp hu'
    exact (hf i j x y (e.symm.injective (hx.trans hy.symm))).1
  have inj : Function.Injective D := by
    intro i j h
    let x : Fin d := ⟨0,by omega⟩
    have hu : e.symm (f i x) ∈ D i := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    exact unique i j _ hu (h ▸ hu)
  have dis : (↑(univ.image D) : Set (Finset (Fin n))).PairwiseDisjoint id := by
    rintro A ha B hb' hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb'
    exact disjoint_left.mpr fun _ hu hu' => hn (congrArg D (unique i j _ hu hu'))
  refine ⟨target e R,target_mem.mpr ⟨target_simple e,fun u => ?_⟩,
    target_robust e (by omega) hsym ho,univ.image D,?_,?_,dis,?_⟩
  · rw [target_degree e hl hsym,hr]
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    constructor
    · have hi : Function.Injective (fun x => e.symm (f i x)) :=
        fun x y h => (hf i i x y (e.symm.injective h)).2
      rw [show (D i).card = d by
        unfold D
        rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]]
    intro a ha hx hy
    obtain ⟨x,_,hx⟩ := mem_image.mp hx
    obtain ⟨y,_,hy⟩ := mem_image.mp hy
    have hxy : x ≠ y := by rintro rfl;exact ha.ne (hx.symm.trans hy)
    refine mem_filter.mpr ⟨mem_univ _,ha,?_⟩
    rw [← hx,← hy,e.apply_symm_apply,e.apply_symm_apply]
    exact ht i x y hxy
  intro A ha B hb' hn
  exact disjoint_left.mpr fun _ hu hu' =>
    disjoint_left.mp (dis ha hb' hn) (mem_filter.mp hu).2.1 (mem_filter.mp hu').2.1

end CliqueOrders

#print axioms CliqueOrders.packedLower
#print axioms CliqueOrders.connectedFamily
