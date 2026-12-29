module

public import RangeTail.FastCover

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

namespace Fast

variable {V Ω : Type} {X : ℕ → Ω → V} {ω : Ω} {P : V → V → ℝ} {x : ℝ}
    {l m : ℕ}

/-- The first departure tests the balance of the incoming transition. -/
def balanceScore (X : ℕ → Ω → V) (P : V → V → ℝ) (ω : Ω) : ℝ :=
  if X 0 ω = X 1 ω then 0 else 4 * P (X 1 ω) (X 0 ω) * (1 - P (X 1 ω) (X 0 ω))

lemma score_known : Known X 2 (balanceScore X P) := by
  intro ω η h
  simp only [balanceScore,h 0 (by decide),h 1 (by decide)]

lemma score_le : balanceScore X P ω ≤ 1 := by
  unfold balanceScore
  split
  · exact zero_le_one
  · nlinarith [sq_nonneg (1-2*P (X 1 ω) (X 0 ω))]

variable [Fintype V]

lemma score_nonneg (hp : ∀ v, Law (P v)) : 0 ≤ balanceScore X P ω := by
  unfold balanceScore
  split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by norm_num) ((hp _).nonneg _))
      (sub_nonneg.mpr ((hp _).le_one _))

lemma reverse_price (hc : m = Fintype.card V) (hm : 3 ≤ m)
    (hw : discovered X m ω = Fintype.card V) (v : V) :
    price (rev X m) univ x (m-1) ω v = if v = X 0 ω then 1 else x := by
  have hseen : (seen X m ω).card = Fintype.card V := hw
  have hall := eq_univ_of_card _ hseen
  have hin : Set.InjOn (fun i => X i ω) (↑(range m) : Set ℕ) :=
    card_image_iff.mp (hseen.trans (by rw [card_range,hc]))
  have iff0 : v ∉ seen (rev X m) (m-1) ω ↔ v = X 0 ω := by
    constructor
    · intro hn
      have hv : v ∈ seen X m ω := hall.symm ▸ mem_univ _
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      by_cases he : i = 0
      · rw [he]
      · have hil := mem_range.mp hi
        exfalso
        apply hn
        refine mem_image.mpr ⟨m-1-i,mem_range.mpr (by omega),?_⟩
        rw [rev,show m-1-(m-1-i)=i by omega]
    · rintro rfl hv
      obtain ⟨i,hi,hv⟩ := mem_image.mp hv
      have hil := mem_range.mp hi
      have : m-1-i = 0 :=
        hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hv
      omega
  simp only [price,mem_univ,true_and,iff0]

lemma first_pair (hp : ∀ v, Law (P v)) (hc : m = Fintype.card V) (hm : 3 ≤ m)
    (hw : discovered X m ω = Fintype.card V) (hx : 0 < x) (hx' : x ≤ 1) :
    row X univ P x ω 1 * row (rev X m) univ P x ω (m-2) ≤
      balanceScore X P ω / 4 + x := by
  have hseen : (seen X m ω).card = Fintype.card V := hw
  have hin : Set.InjOn (fun i => X i ω) (↑(range m) : Set ℕ) :=
    card_image_iff.mp (hseen.trans (by rw [card_range,hc]))
  have hne : X 0 ω ≠ X 1 ω := fun he =>
    Nat.zero_ne_one (hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) he)
  let p := P (X 1 ω) (X 0 ω)
  have hr (v : V) : price (rev X m) univ x (m-2+1) ω v =
      x + if v = X 0 ω then 1-x else 0 := by
    rw [show m-2+1=m-1 by omega, reverse_price hc hm hw]
    split <;> ring
  have hb : row (rev X m) univ P x ω (m-2) = x+p*(1-x) := by
    unfold row
    have he : rev X m (m-2) ω = X 1 ω := by rw [rev,show m-1-(m-2)=1 by omega]
    simp only [he,hr,mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_mul,(hp _).total,
      one_mul,sum_ite_eq',mem_univ,ite_true,p]
  have ha : row X univ P x ω 1 + row (rev X m) univ P x ω (m-2) ≤ 1+x := by
    have hb' : rev X m (m-2) ω = X 1 ω := by rw [rev,show m-1-(m-2)=1 by omega]
    unfold row
    rw [hb',← sum_add_distrib]
    calc
      _ ≤ ∑ v, P (X 1 ω) v * (1+x) := by
        refine sum_le_sum fun v _ => ?_
        rw [← mul_add]
        have hB : univ ⊆ seen X m ω := (eq_univ_of_card _ hseen).symm.subset
        have h := prices_pair hB (i := 1) (by omega) hx' v
        rw [show m-1-1=m-2 by omega] at h
        exact mul_le_mul_of_nonneg_left h ((hp _).nonneg v)
      _ = _ := by rw [← sum_mul,(hp _).total,one_mul]
  have hrp : 0 ≤ row (rev X m) univ P x ω (m-2) := hx.le.trans (row_bounds hp hx').1
  apply le_trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr ha) hrp)
  rw [hb,balanceScore,ite_eq_right hne]
  have hp0 : 0 ≤ p := (hp _).nonneg _
  have hp1 : p ≤ 1 := (hp _).le_one _
  calc
    _ = x + p*(1-p)*(1-x)^2 := by ring
    _ ≤ x + p*(1-p) := by
      exact add_le_add_right (mul_le_of_le_one_right
        (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (by nlinarith)) _
    _ = _ := by unfold p; ring

lemma stable_rows (hp : ∀ v, Law (P v)) (hc : l+3 = Fintype.card V)
    (hw : discovered X (l+3) ω = Fintype.card V) (hx : 0 < x) (hx' : x ≤ 1) :
    (∏ i ∈ range (l+2), row X univ P x ω i) *
      (∏ i ∈ range (l+2), row (rev X (l+3)) univ P x ω i) ≤
      (((1+x)/2)^l)^2 * (balanceScore X P ω/4+x) * row X univ P x ω 0 := by
  let f := row X univ P x ω
  let g := row (rev X (l+3)) univ P x ω
  have hf (i : ℕ) : 0 ≤ f i := hx.le.trans (row_bounds hp hx').1
  have hg (i : ℕ) : 0 ≤ g i := hx.le.trans (row_bounds hp hx').1
  have hB : univ ⊆ seen X (l+3) ω := (eq_univ_of_card _ hw).symm.subset
  change (∏ i ∈ range (l+2), f i) * (∏ i ∈ range (l+2), g i) ≤ _
  rw [prod_range_succ' f (l+1),prod_range_succ' g (l+1),mul_mul_mul_comm,
    ← prod_range_reflect (fun i => g (i+1)),← prod_mul_distrib,prod_range_succ']
  refine mul_le_mul (mul_le_mul ?_ ?_ (mul_nonneg (hf _) (hg _)) (sq_nonneg _))
    (mul_le_of_le_one_right (hf _) (row_bounds hp hx').2) (mul_nonneg (hf _) (hg _))
    (mul_nonneg (sq_nonneg _) (add_nonneg (div_nonneg (score_nonneg hp) (by norm_num)) hx.le))
  · calc
      _ ≤ ∏ _i ∈ range l, ((1+x)/2)^2 := by
        refine prod_le_prod₀ (fun i _ => mul_nonneg (hf _) (hg _)) ?_
        intro i hi
        have hi' := mem_range.mp hi
        have hu := rows_pair hp hB (i := i+1+1) (by omega) hx hx'
        rw [show l+3-1-(i+1+1)=l+1-1-(i+1)+1 by omega] at hu
        exact hu
      _ = _ := by rw [prod_const,card_range,← pow_mul,Nat.mul_comm,pow_mul]
  · have hi := first_pair hp hc (by omega) hw hx hx'
    rw [show l+3-2 = l+1-1-0+1 by omega] at hi
    exact hi

def benefit (X : ℕ → Ω → V) (P : V → V → ℝ) (x : ℝ) (ω : Ω) :=
  (balanceScore X P ω / 4 + x) * row X univ P x ω 0

lemma benefit_nonneg (hp : ∀ v, Law (P v)) (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ benefit X P x ω :=
  mul_nonneg (add_nonneg (div_nonneg (score_nonneg hp) (by norm_num)) hx.le)
    (hx.le.trans (row_bounds hp hx').1)

lemma stable_path (hp : ∀ v, Law (P v)) (hc : l+3 = Fintype.card V)
    (hw : discovered X (l+3) ω = Fintype.card V) (hx : 0 < x) (hx' : x ≤ 1) :
    1 ≤ (((1+x)/2)^l)^2 * (benefit X P x ω * payoff X univ P x (l+2) ω) *
      payoff (rev X (l+3)) univ P x (l+2) ω := by
  have hB : univ ⊆ seen X (l+3) ω := (eq_univ_of_card _ hw).symm.subset
  have hR : univ ⊆ seen (rev X (l+3)) (l+3) ω := by rwa [seen_rev]
  have hc' : (univ : Finset V).card = l+3 := (card_univ.trans hc.symm)
  have h₁ := discount_payoff hp hB hc'.le hx hx'
  have h₂ := discount_payoff hp hR hc'.le hx hx'
  rw [hc',Nat.sub_self,pow_zero] at h₁ h₂
  have ha := mul_le_mul h₁ h₂ zero_le_one (zero_le_one.trans h₁)
  rw [one_mul,mul_mul_mul_comm] at ha
  apply le_trans ha
  apply le_trans (mul_le_mul_of_nonneg_left (stable_rows hp hc hw hx hx')
    (mul_nonneg (payoff_nonneg hp hx hx') (payoff_nonneg hp hx hx')))
  unfold benefit
  exact le_of_eq (by ring)

variable [Fintype Ω] {μ : Ω → ℝ} {π : V → ℝ}

lemma benefit_bound (h : Walk μ X m π P (fun _ => False)) (hl : l+1 < m)
    (hx : 0 < x) (hx' : x ≤ 1) :
    ∑ ω, μ ω * (benefit X P x ω * payoff X univ P x (l+1) ω) ≤
      (∑ ω, μ ω * balanceScore X P ω)/4 + x := by
  induction l with
  | zero =>
    calc
      _ ≤ ∑ ω, μ ω * (balanceScore X P ω / 4 + x) := by
        apply sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (h.nonneg _)
        have hr : 0 < row X univ P x ω 0 := hx.trans_le (row_bounds h.rowLaw hx').1
        have hb : 0 ≤ balanceScore X P ω / 4 + x :=
          add_nonneg (div_nonneg (score_nonneg h.rowLaw) (by norm_num)) hx.le
        simp only [benefit,payoff,range_one,prod_singleton,zero_add]
        rw [mul_assoc, mul_div_cancel₀ _ hr.ne']
        exact mul_le_of_le_one_right hb (price_bounds hx' _).2
      _ = _ := by
        simp only [mul_add,div_eq_mul_inv,←mul_assoc,sum_add_distrib,←sum_mul,h.total,one_mul]
  | succ l ih =>
    have hk : Known X (l+1+1) (benefit X P x) := by
      intro ω η he
      unfold benefit
      have hq := score_known (P := P) (X := X) ω η (fun i hi => he i (by omega))
      rw [hq]
      exact congrArg (_ * ·)
        (row_known (B := univ) (P := P) (x := x) (i := 0) ω η (fun i hi => he i (by omega)))
    rw [payoff_step (forwardSteps h) h.rowLaw hl univ hx hx' _ hk]
    exact ih (by omega)

lemma squared_event (h : Law μ) (E : Ω → Prop) (f g : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ ω, E ω → 1 ≤ c^2 * f ω * g ω) :
    prob μ E ^ 2 ≤ c^2 * (∑ ω, μ ω * f ω) * ∑ ω, μ ω * g ω := by
  let a (ω : Ω) := Real.sqrt (μ ω * f ω)
  let b (ω : Ω) := Real.sqrt (μ ω * g ω)
  have ha (ω : Ω) : a ω ^ 2 = μ ω * f ω := Real.sq_sqrt (mul_nonneg (h.nonneg _) (hf ω))
  have hb (ω : Ω) : b ω ^ 2 = μ ω * g ω := Real.sq_sqrt (mul_nonneg (h.nonneg _) (hg ω))
  have hut : prob μ E ≤ c * ∑ ω, a ω * b ω := by
    rw [prob,sum_filter,mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have hp : 0 ≤ c * (a ω * b ω) :=
      mul_nonneg hc (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    split
    · rename_i hω
      apply le_of_sq_le_sq _ hp
      rw [mul_pow,mul_pow,ha,hb]
      calc
        _ ≤ μ ω ^ 2 * (c^2 * f ω * g ω) :=
          le_mul_of_one_le_right (sq_nonneg _) (hw ω hω)
        _ = _ := by ring
    · exact hp
  have ht := pow_le_pow_left₀ (h.prob_nonneg E) hut 2
  rw [mul_pow] at ht
  refine ht.trans ?_
  have hh := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [ha,hb] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

lemma positive_stability (h : Walk μ X (l+3) π P (fun _ => False)) (hc : l+3 = Fintype.card V)
    (hx : 0 < x) (hx' : x ≤ 1) :
    prob μ (fun ω => discovered X (l+3) ω = Fintype.card V) ^ 2 ≤
      (((1+x)/2)^l)^2 * ((∑ ω, μ ω * balanceScore X P ω)/4 + x) := by
  have ht := squared_event h.toLaw (fun ω => discovered X (l+3) ω = Fintype.card V)
    (fun ω => benefit X P x ω * payoff X univ P x (l+2) ω)
    (payoff (rev X (l+3)) univ P x (l+2))
    (fun ω => mul_nonneg (benefit_nonneg h.rowLaw hx hx') (payoff_nonneg h.rowLaw hx hx'))
    (fun ω => payoff_nonneg h.rowLaw hx hx')
    (show 0 ≤ ((1+x)/2)^l by positivity)
    (fun ω hw => stable_path h.rowLaw hc hw hx hx')
  rw [mean_payoff h.toLaw (reverseSteps h) h.rowLaw (by omega) _ hx hx',mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (benefit_bound h (by omega) hx hx') (sq_nonneg _))

open scoped Topology

lemma stability (h : Walk μ X (l+3) π P (fun _ => False)) (hc : l+3 = Fintype.card V) :
    prob μ (fun ω => discovered X (l+3) ω = Fintype.card V) ^ 2 ≤
      ((1/2:ℝ)^(l+3-2))^2 * (∑ ω, μ ω * balanceScore X P ω) := by
  let s := ∑ ω, μ ω * balanceScore X P ω
  let f (x : ℝ) := (((1+x)/2)^l)^2 * (s/4 + x)
  have hf : Continuous f :=
    ((((continuous_const.add continuous_id).div_const (2:ℝ)).pow _).pow _).mul
      (continuous_const.add continuous_id)
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have he : f 0 = ((1/2:ℝ)^(l+3-2))^2 * s := by
    unfold f
    rw [show l+3-2=l+1 by omega,pow_succ,add_zero,add_zero]
    ring
  rw [← show f 0 = _ from he]
  exact le_of_tendsto_of_tendsto (b := 𝓝[>] (0:ℝ)) tendsto_const_nhds
    hf.continuousWithinAt.tendsto
    ((h₀.and h₁).mono fun t ht => positive_stability h hc ht.1 ht.2.le)

end Fast

open Fast

/-- A sharp multiplicative correction given by the first transition. See `thm:stable`. -/
theorem coverStability {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 3 ≤ Fintype.card V) :
    (prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V))^2 ≤
      ((1/2:ℝ)^(Fintype.card V-2))^2 *
        ∑ ω, μ ω * (if X 0 ω = X 1 ω then 0 else
          4 * P (X 1 ω) (X 0 ω) * (1 - P (X 1 ω) (X 0 ω))) := by
  generalize hcard : Fintype.card V = m at hn h ⊢
  have hc := hcard.symm
  obtain ⟨l,rfl⟩ : ∃ l, m = l+3 := ⟨m-3, by omega⟩
  rw [show (fun ω => discovered X (l+3) ω = l+3) =
    (fun ω => discovered X (l+3) ω = Fintype.card V) from
    funext fun ω => congrArg (discovered X (l+3) ω = ·) hc]
  exact stability h hc

end RangeTail
