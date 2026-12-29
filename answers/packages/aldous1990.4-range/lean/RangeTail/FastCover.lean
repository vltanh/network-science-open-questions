module

public import RangeTail.FastTilt

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

namespace Fast

variable {V Ω : Type} {X : ℕ → Ω → V} {P : V → V → ℝ} {B : Finset V} {x : ℝ}
  {m i l : ℕ} {ω : Ω}

lemma seen_rev (X : ℕ → Ω → V) (m : ℕ) (ω : Ω) : seen (rev X m) m ω = seen X m ω := by
  ext v
  simp only [seen,mem_image,mem_range,rev]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,by omega,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨m-1-j,by omega,?_⟩
    rw [show m-1-(m-1-j) = j by omega]

/-- Including the first observation, the product discounts every index except
the first occurrences of the observed target states. -/
lemma numerator (X : ℕ → Ω → V) (B : Finset V) (x : ℝ) (ω : Ω) (m : ℕ) :
    (∏ i ∈ range m, price X B x i ω (X i ω)) * x^(B ∩ seen X m ω).card = x^m := by
  induction m with
  | zero => simp [seen]
  | succ m ih =>
    have hs : seen X (m+1) ω = insert (X m ω) (seen X m ω) := by
      simp [seen,range_add_one]
    rw [prod_range_succ,hs,pow_succ,← ih]
    by_cases hB : X m ω ∈ B
    · rw [inter_insert_of_mem hB]
      by_cases hm : X m ω ∈ seen X m ω
      · rw [insert_eq_of_mem (mem_inter.mpr ⟨hB,hm⟩)]
        simp only [price,hB,hm,not_true_eq_false,and_false,ite_false]
        ring
      · rw [card_insert_of_notMem (by simp [hm]),pow_succ]
        simp only [price,hB,hm,not_false_eq_true,and_self,ite_true]
        ring
    · rw [inter_insert_of_notMem hB]
      simp only [price,hB,false_and,ite_false]
      ring

lemma discount (hB : B ⊆ seen X (l+1) ω) (hc : B.card ≤ l+1)
    (hx : 0 < x) (hx' : x ≤ 1) :
    x^(l+1-B.card) ≤ ∏ i ∈ range l, price X B x (i+1) ω (X (i+1) ω) := by
  have h := numerator X B x ω (l+1)
  rw [inter_eq_left.mpr hB, prod_range_succ'] at h
  apply le_of_mul_le_mul_right _ (pow_pos hx B.card)
  rw [← pow_add, Nat.sub_add_cancel hc, ← h]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx.le _)
  exact mul_le_of_le_one_right
    (prod_nonneg fun i _ => hx.le.trans (price_bounds hx' _).1) (price_bounds hx' _).2

lemma prices_pair (hB : B ⊆ seen X m ω) (hi : i < m) (hx : x ≤ 1) (v : V) :
    price X B x (i+1) ω v + price (rev X m) B x (m-1-i+1) ω v ≤ 1+x := by
  by_cases hv : v ∈ B ∧ v ∉ seen X (i+1) ω
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp (hB hv.1)
    have hlt := mem_range.mp hj
    have hj' : i < j := by
      by_contra! h
      exact hv.2 (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
    have hseen : X j ω ∈ seen (rev X m) (m-1-i+1) ω := by
      refine mem_image.mpr ⟨m-1-j,mem_range.mpr (by omega),?_⟩
      simp only [rev,show m-1-(m-1-j) = j by omega]
    rw [price, ite_eq_left hv, price, ite_eq_right (fun h => h.2 hseen)]
  · rw [price,ite_eq_right hv]
    linarith [(price_bounds (B := B) (X := rev X m) (i := m-1-i+1) (ω := ω) hx v).2]

variable [Fintype V]

lemma rows_pair (hp : ∀ v, Law (P v)) (hB : B ⊆ seen X m ω) (hi : i < m)
    (hx : 0 < x) (hx' : x ≤ 1) :
    row X B P x ω i * row (rev X m) B P x ω (m-1-i) ≤ ((1+x)/2)^2 := by
  have hs : row X B P x ω i + row (rev X m) B P x ω (m-1-i) ≤ 1+x := by
    have he : rev X m (m-1-i) ω = X i ω := by rw [rev,show m-1-(m-1-i) = i by omega]
    unfold row
    rw [he,← sum_add_distrib]
    calc
      _ ≤ ∑ v, P (X i ω) v * (1+x) := by
        refine sum_le_sum fun v _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (prices_pair hB hi hx' v) ((hp _).nonneg v)
      _ = _ := by rw [← sum_mul,(hp _).total, one_mul]
  have ha : 0 ≤ row X B P x ω i := hx.le.trans (row_bounds hp hx').1
  have hb : 0 ≤ row (rev X m) B P x ω (m-1-i) := hx.le.trans (row_bounds hp hx').1
  generalize row X B P x ω i = a at *
  generalize row (rev X m) B P x ω (m-1-i) = b at *
  nlinarith [sq_nonneg (a-b),pow_le_pow_left₀ (add_nonneg ha hb) hs 2]


/-- Pair interior departures at the same state. The two endpoint factors cost at most one. -/
lemma denominators (hp : ∀ v, Law (P v)) (hB : B ⊆ seen X (l+2) ω)
    (hx : 0 < x) (hx' : x ≤ 1) :
    (∏ i ∈ range (l+1), row X B P x ω i) *
      (∏ i ∈ range (l+1), row (rev X (l+2)) B P x ω i) ≤
      (((1+x)/2)^l)^2 := by
  let f := row X B P x ω
  let g := row (rev X (l+2)) B P x ω
  have hf (i : ℕ) : 0 ≤ f i := hx.le.trans (row_bounds hp hx').1
  have hg (i : ℕ) : 0 ≤ g i := hx.le.trans (row_bounds hp hx').1
  change (∏ i ∈ range (l+1), f i) * (∏ i ∈ range (l+1), g i) ≤ _
  rw [prod_range_succ',prod_range_succ',mul_mul_mul_comm]
  apply le_trans (mul_le_of_le_one_right
    (mul_nonneg (prod_nonneg fun i _ => hf _) (prod_nonneg fun i _ => hg _))
    ((mul_le_of_le_one_left (hg 0) (row_bounds hp hx').2).trans (row_bounds hp hx').2))
  rw [← prod_range_reflect (fun i => g (i+1)),← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ range l, ((1+x)/2)^2 := by
      refine prod_le_prod₀ (fun i _ => mul_nonneg (hf _) (hg _)) ?_
      intro i hi
      have hil := mem_range.mp hi
      have hi' := rows_pair hp hB (i := i+1) (by omega) hx hx'
      rw [show l+2-1-(i+1) = l-1-i+1 by omega] at hi'
      exact hi'
    _ = _ := by rw [prod_const,card_range,← pow_mul,Nat.mul_comm,pow_mul]

lemma discount_payoff (hp : ∀ v, Law (P v)) (hB : B ⊆ seen X (l+1) ω)
    (hc : B.card ≤ l+1) (hx : 0 < x) (hx' : x ≤ 1) :
    x^(l+1-B.card) ≤ payoff X B P x l ω * ∏ i ∈ range l, row X B P x ω i := by
  have ht : 0 < ∏ i ∈ range l, row X B P x ω i :=
    prod_pos fun i _ => hx.trans_le (row_bounds hp hx').1
  rw [payoff,prod_div_distrib,div_mul_cancel₀ _ ht.ne']
  exact discount hB hc hx hx'

lemma compare {a b d e c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : t ≤ a*d) (hg : t ≤ b*e) (h : d*e ≤ c^2) :
    t ≤ c*((a+b)/2) := by
  have h₀ : t^2 ≤ (c*((a+b)/2))^2 := by
    calc
      _ ≤ (a*d)*(b*e) := by rw [sq]; exact mul_le_mul hf hg ht (ht.trans hf)
      _ = a*b*(d*e) := mul_mul_mul_comm _ _ _ _
      _ ≤ a*b*c^2 := mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)
      _ ≤ ((a+b)/2)^2*c^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a-b)]) (sq_nonneg c)
      _ = _ := by ring
  exact le_of_sq_le_sq h₀ (by positivity)

lemma pathwise (hp : ∀ v, Law (P v)) (hB : B ⊆ seen X (l+2) ω)
    (hc : B.card ≤ l+2) (hx : 0 < x) (hx' : x ≤ 1) :
    x^(l+2-B.card) ≤ ((1+x)/2)^l * ((payoff X B P x (l+1) ω +
      payoff (rev X (l+2)) B P x (l+1) ω)/2) := by
  have hb : B ⊆ seen (rev X (l+2)) (l+2) ω := by rwa [seen_rev]
  exact compare (payoff_nonneg hp hx hx') (payoff_nonneg hp hx hx') (by positivity) (by positivity)
    (discount_payoff hp hB hc hx hx') (discount_payoff hp hb hc hx hx')
    (denominators hp hB hx hx')


variable [Fintype Ω] {μ : Ω → ℝ} {π : V → ℝ}

lemma positive_discount (h : Walk μ X (l+2) π P (fun _ => False))
    (B : Finset V) (hc : B.card ≤ l+2) (hx : 0 < x) (hx' : x ≤ 1) :
    prob μ (fun ω => B ⊆ seen X (l+2) ω) * x^(l+2-B.card) ≤ ((1+x)/2)^l := by
  let f := payoff X B P x (l+1)
  let g := payoff (rev X (l+2)) B P x (l+1)
  let c := ((1+x)/2)^l
  have hab : 0 ≤ c := by unfold c; positivity
  have hf : ∑ ω, μ ω * f ω = 1 :=
    mean_payoff h.toLaw (forwardSteps h) h.rowLaw (by omega) B hx hx'
  have hg : ∑ ω, μ ω * g ω = 1 :=
    mean_payoff h.toLaw (reverseSteps h) h.rowLaw (by omega) B hx hx'
  rw [prob,sum_filter,sum_mul]
  calc
    _ ≤ ∑ ω, c/2 * (μ ω * f ω + μ ω * g ω) := by
      apply sum_le_sum
      intro ω _
      have hμ := h.nonneg ω
      split
      · rename_i hw
        apply le_trans (mul_le_mul_of_nonneg_left (pathwise h.rowLaw hw hc hx hx') hμ)
        change μ ω * (c*((f ω + g ω)/2)) ≤ _
        exact le_of_eq (by ring)
      · have h₁ : 0 ≤ f ω := payoff_nonneg h.rowLaw hx hx'
        have h₂ : 0 ≤ g ω := payoff_nonneg h.rowLaw hx hx'
        rw [zero_mul]
        positivity
    _ = c := by rw [← mul_sum,sum_add_distrib,hf,hg]; ring

end Fast

open Fast
open scoped Topology

/-- A finite bound for covering a prescribed target set, including the zero discount. See `thm:target`. -/
theorem targetCover {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {m : ℕ} {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X m π P (fun _ => False))
    (hm : 2 ≤ m) (B : Finset V) (hb : B.card ≤ m) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob μ (fun ω => B ⊆ (range m).image (fun i => X i ω)) * x^(m - B.card) ≤
      ((1+x)/2)^(m-2) := by
  obtain ⟨l,rfl⟩ : ∃ l, m = l+2 := ⟨m-2, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hp : 0 < x
  · exact positive_discount h B hb hp hx'
  obtain rfl : x = 0 := le_antisymm (le_of_not_gt hp) hx
  let f (t : ℝ) := prob μ (fun ω => B ⊆ seen X (l+2) ω) * t^(l+2-B.card)
  let g (t : ℝ) := ((1+t)/2)^l
  have hf : Continuous f := continuous_const.mul (continuous_id.pow _)
  have hg : Continuous g :=
    ((continuous_const.add continuous_id).div_const (2:ℝ)).pow _
  change f 0 ≤ g 0
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0:ℝ)) hf.continuousWithinAt.tendsto
    hg.continuousWithinAt.tendsto
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  exact (h₀.and h₁).mono fun t ht => positive_discount h B hb ht.1 ht.2.le


lemma fullTarget {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {m : ℕ} {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X m π P (fun _ => False))
    (hm : 2 ≤ m) (hn : Fintype.card V ≤ m) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob μ (fun ω => discovered X m ω = Fintype.card V) * x^(m - Fintype.card V) ≤
      ((1+x)/2)^(m-2) := by
  have ht := targetCover h hm univ (by simpa using hn) x hx hx'
  rw [card_univ] at ht
  refine le_trans (mul_le_mul_of_nonneg_right (h.toLaw.prob_mono ?_) (pow_nonneg hx _)) ht
  intro ω hw
  exact (eq_univ_of_card _ hw).symm.subset

/-- Full coverage in the minimum number of observations. See `cor:fastest`. -/
theorem fastestCover {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 2 ≤ Fintype.card V) :
    prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) ≤
      (1/2:ℝ)^(Fintype.card V-2) := by
  simpa using fullTarget h hn le_rfl 0 le_rfl zero_le_one

/-- Arbitrary starting laws in the simple graph case. See `cor:graphfast`. -/
theorem graphCover {V : Type} [Fintype V] [Nonempty V] (m : ℕ) (hm : 2 ≤ m)
    (hn : Fintype.card V ≤ m) (ν : V → ℝ) (hν : Law ν) (E : V → V → Prop)
    (he : ∀ v w, E v w → E w v) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob (wordMass ν (simpleWalk E) (fun _ => False) m) (fun ω =>
      discovered (coord V m) m ω = Fintype.card V) * x^(m - Fintype.card V) ≤
      (Fintype.card V : ℝ)^2 * ((1+x)/2)^(m-2) := by
  obtain ⟨π,hπ,hb,hv⟩ := simple_stationary E he
  have hp := simple_law E
  have hs := fullTarget (wordWalk V m π _ (fun _ => False) hπ hp hb) hm hn x hx hx'
  let C := (Fintype.card V : ℝ)^2
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hC : 1 ≤ C := by unfold C; nlinarith
  have hd (v : V) : ν v ≤ C * π v := by
    apply le_trans (hν.le_one v)
    rw [mul_comm]
    exact (div_le_iff₀ (show 0 < C by linarith)).mp (hv v)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (show 0 ≤ C by linarith))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)
  rw [prob,prob,mul_sum]
  exact sum_le_sum fun ω _ => word_bound hp m hC hd ω

end RangeTail
