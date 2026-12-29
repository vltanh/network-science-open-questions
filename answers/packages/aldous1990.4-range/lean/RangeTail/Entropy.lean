module

public import RangeTail.Tangent

@[expose] public section
open Finset
open Real (exp log exp_pos exp_add exp_log exp_neg add_one_le_exp log_nonneg)
open scoped Classical
noncomputable section

namespace RangeTail

variable {V Ω : Type} [Fintype V] [Fintype Ω] {μ ν : Ω → ℝ}

private lemma entropy_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < b → 0 < a) (t : ℝ) :
    b*t + b ≤ b * log (b/a) + a * exp t := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · simpa using mul_nonneg ha (exp_pos t).le
  have ha' := hab hb
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t - log (b/a))) hb.le
  rw [Real.exp_sub, exp_log (div_pos hb ha'),
    show b * (exp t / (b/a)) = a * exp t by field_simp] at h
  linarith

/-- A rare event has small mass under a change of law with small relative entropy. -/
lemma entropy_tail (hμ : Law μ) (hν : Law ν) (hs : ∀ ω, 0 < ν ω → 0 < μ ω)
    (E : Ω → Prop) {t : ℝ} (he : prob μ E ≤ exp (-t)) : t * prob ν E ≤ entropy ν μ + 1 := by
  have h (ω : Ω) :
      t * (if E ω then ν ω else 0) + ν ω ≤ ν ω * log (ν ω / μ ω) +
        μ ω + exp t * (if E ω then μ ω else 0) := by
    by_cases hE : E ω
    · simp only [hE,ite_true]
      linarith [entropy_point (hμ.nonneg ω) (hν.nonneg ω) (hs ω) t, hμ.nonneg ω]
    · simp [hE]
      simpa using entropy_point (hμ.nonneg ω) (hν.nonneg ω) (hs ω) 0
  have h1 := sum_le_sum (s := univ) fun ω _ => h ω
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, hμ.total, hν.total] at h1
  have h2 := mul_le_mul_of_nonneg_left he (exp_pos t).le
  rw [← exp_add, add_neg_cancel, Real.exp_zero] at h2
  unfold prob entropy
  unfold prob at h2
  linarith

lemma tail_expect (hν : Law ν) (f : Ω → ℝ) {b r : ℝ} (hb : 0 ≤ b)
    (hf : ∀ ω, f ω ≤ r) :
    ∑ ω, ν ω * f ω ≤ b + r * prob ν (fun ω => b < f ω) := by
  have h (ω : Ω) : ν ω * f ω ≤ ν ω * b + r * (if b < f ω then ν ω else 0) := by
    split
    · linarith [mul_le_mul_of_nonneg_left (hf ω) (hν.nonneg ω), mul_nonneg (hν.nonneg ω) hb]
    · rename_i h'
      simpa using mul_le_mul_of_nonneg_left (le_of_not_gt h') (hν.nonneg ω)
  apply (sum_le_sum (s := univ) fun ω _ => h ω).trans_eq
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hν.total, one_mul, prob, sum_filter]

omit [Fintype Ω] in
lemma excess_le (X : ℕ → Ω → V) (m : ℕ) (k : V → ℕ) (a w : V → ℝ)
    (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (ω : Ω) :
    excess X m k a w ω ≤ m := by
  apply le_trans _ (visits_sum_real X m ω).le
  apply sum_le_sum
  intro v _
  exact (mul_le_mul_of_nonneg_left (gap_le_count (k v) _ (ha v)) (hw v).1).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (hw v).2)

omit [Fintype V] in
lemma gap_average (hν : Law ν) (X : ℕ → Ω → V) (m k : ℕ) (v : V) :
    ∑ ω, ν ω * gap k (∑ η, ν η * (visits X m η v : ℝ)) (visits X m ω v) =
      capDiff ν X m k v := by
  let a := ∑ ω, ν ω * (visits X m ω v : ℝ)
  change ∑ ω, ν ω * gap k a (visits X m ω v) = _
  unfold gap
  simp only [mul_sub (ν _),mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (ν _) (cdf k a),← mul_sum, ← sum_mul, hν.total,one_mul]
  simp only [a, sub_self, mul_zero, add_zero, capDiff]

lemma gap_weighted (hν : Law ν) (X : ℕ → Ω → V) (m : ℕ) (k : V → ℕ) (w : V → ℝ) :
    ∑ ω, ν ω * excess X m k (fun v => ∑ η, ν η * (visits X m η v : ℝ)) w ω =
      ∑ v, w v * capDiff ν X m (k v) v := by
  unfold excess
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_left_comm (ν _) (w v), ← mul_sum, gap_average hν X]

private lemma comparison_calculus {A ε c t n : ℝ} {m : ℕ} {f : Ω → ℝ}
    (hμ : Law μ) (hν : Law ν) (hs : ∀ ω, 0 < ν ω → 0 < μ ω)
    (hA : 1 ≤ A) (hε : 0 < ε) (ht : 0 < t) (hn : 0 < n)
    (hc : 4*A*c = ε*t) (hnc : 1 ≤ c*n) (hm : (m : ℝ) ≤ A*n)
    (he : entropy ν μ ≤ c*n) (hf : ∀ ω, f ω ≤ m)
    (hp : prob μ (fun ω => ε/2*n < f ω) ≤ exp (-t*n)) :
    ∑ ω, ν ω * f ω ≤ ε*n := by
  let E (ω : Ω) := ε/2*n < f ω
  have hE := entropy_tail hμ hν hs E (t := t*n) (by rwa [← neg_mul])
  have h1 : A * prob ν E ≤ ε/2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < t*n by positivity)).mp
    have h2 : t*n * prob ν E ≤ 2*c*n := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ A), congrArg (· * n) hc]
  apply (tail_expect hν f (b := ε/2*n) (by positivity) hf).trans
  change ε/2*n + m * prob ν E ≤ ε*n
  linarith [mul_le_mul_of_nonneg_right hm (hν.prob_nonneg E), mul_le_mul_of_nonneg_right h1 hn.le]

/-- Under a change of law of small relative entropy, the sum of the positive mean
capped count gaps against Poisson variables at the new means is small. See `thm:entropy`. -/
theorem poissonComparison (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ ν : Ω → ℝ, Law ν → (∀ ω, 0 < ν ω → 0 < μ ω) →
      entropy ν μ ≤ c * Fintype.card V → ∀ k : V → ℕ,
      (∑ v, max 0 (capDiff ν X m (k v) v)) ≤ ε * Fintype.card V := by
  obtain ⟨t,ht,n₀,hT⟩ := poissonTangent A (ε/2) hA (by positivity)
  have ha : 0 < A := by linarith
  let c := ε*t / (4*A)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n₁,hn₁⟩ := exists_nat_gt (1/c)
  refine ⟨c,hc,max n₀ n₁,?_⟩
  intro V Ω _ _ μ X m π P R h hn hm ν hν hs he k
  let a (v : V) := ∑ ω, ν ω * (visits X m ω v : ℝ)
  let w (v : V) := if 0 ≤ capDiff ν X m (k v) v then (1:ℝ) else 0
  have h1 (v : V) : 0 ≤ a v :=
    sum_nonneg fun ω _ => mul_nonneg (hν.nonneg ω) (Nat.cast_nonneg _)
  have hw (v : V) : 0 ≤ w v ∧ w v ≤ 1 := by unfold w; split <;> simp
  have hl : 1 ≤ c * Fintype.card V := by
    have h2 : (n₁ : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr ((max_le_iff.mp hn).2)
    linarith [(div_lt_iff₀ hc).mp (hn₁.trans_le h2)]
  have hn0 : (0 : ℝ) < Fintype.card V := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hh]
  have h2 := comparison_calculus h.toLaw hν hs hA hε ht hn0
    (by unfold c; field_simp : 4*A*c = ε*t) hl hm he (excess_le X m k a w h1 hw)
    (hT V Ω μ X m π P R h (max_le_iff.mp hn).1 hm k a w h1 hw)
  apply le_trans _ h2
  unfold a
  rw [gap_weighted hν]
  refine sum_le_sum fun v _ => ?_
  unfold w
  split
  · rename_i hp
    simp [max_eq_right hp]
  · rename_i hp
    simp [max_eq_left (le_of_not_ge hp)]

lemma Law.condition (hμ : Law μ) {E : Ω → Prop} {r : ℝ} (he : exp (-r) ≤ prob μ E) :
    ∃ ν : Ω → ℝ, Law ν ∧ (∀ ω, 0 < ν ω → 0 < μ ω ∧ E ω) ∧ entropy ν μ ≤ r := by
  let p := prob μ E
  have hp : 0 < p := lt_of_lt_of_le (exp_pos _) he
  let ν (ω : Ω) := if E ω then μ ω / p else 0
  have hv : Law ν := by
    constructor
    · intro ω
      unfold ν
      split
      · exact div_nonneg (hμ.nonneg ω) hp.le
      · exact le_rfl
    · unfold ν
      rw [← sum_filter]
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv]
      exact div_self hp.ne'
  have hs (ω : Ω) (hω : 0 < ν ω) : 0 < μ ω ∧ E ω := by
    unfold ν at hω
    split at hω
    · rename_i h'
      exact ⟨(div_pos_iff_of_pos_right hp).mp hω,h'⟩
    · exact False.elim (lt_irrefl _ hω)
  refine ⟨ν,hv,hs,?_⟩
  have h1 (ω : Ω) : ν ω * log (ν ω / μ ω) = ν ω * -log p := by
    rcases eq_or_lt_of_le (hv.nonneg ω) with h0 | h0
    · simp [← h0]
    obtain ⟨hu,hE⟩ := hs ω h0
    have h2 : ν ω / μ ω = p⁻¹ := by
      simp only [ν,hE,ite_true]
      field_simp
    rw [h2,Real.log_inv]
  simp only [entropy,h1, ← sum_mul,hv.total,one_mul]
  have h2 := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp] at h2
  unfold p
  linarith

lemma Law.mean_gt (hν : Law ν) {r : ℝ} {f : Ω → ℝ}
    (hf : ∀ ω, 0 < ν ω → r < f ω) : r < ∑ ω, ν ω * f ω := by
  have h (ω : Ω) : ν ω * r ≤ ν ω * f ω := by
    rcases eq_or_lt_of_le (hν.nonneg ω) with h0 | h0
    · simp [← h0]
    exact (mul_lt_mul_of_pos_left (hf ω h0) h0).le
  obtain ⟨ω,hω,hne⟩ := exists_ne_zero_of_sum_ne_zero (hν.total.trans_ne one_ne_zero)
  have hp : 0 < ν ω := lt_of_le_of_ne (hν.nonneg ω) hne.symm
  have hs := sum_lt_sum (fun ω _ => h ω)
    ⟨ω,hω,mul_lt_mul_of_pos_left (hf ω hp) hp⟩
  rwa [← sum_mul,hν.total,one_mul] at hs

private lemma dominated_mixture {J : Type} [Fintype J] (w : J → ℝ) (k : J → ℕ)
    (f : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j ≤ 1) :
    ∃ l : ℕ, ∑ j, w j * f (k j) ≤ max 0 (f l) := by
  by_cases h : (univ : Finset J).Nonempty
  · obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => f (k j)) h
    refine ⟨k j,?_⟩
    apply le_trans (b := ∑ i, w i * max 0 (f (k j)))
    · exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left ((hj i hi).trans (le_max_right _ _)) (hw i)
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (le_max_left _ _) ht
  · exact ⟨0,by rw [not_nonempty_iff_eq_empty.mp h, sum_empty]; exact le_max_left _ _⟩

lemma visits_mean_total (hν : Law ν) (X : ℕ → Ω → V) (m : ℕ) :
    ∑ v, ∑ ω, ν ω * (visits X m ω v : ℝ) = m := by
  rw [sum_comm]
  simp [← mul_sum, ← sum_mul,hν.total]

private lemma mix_expect {J : Type} [Fintype J] (ν : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ)
    (k : V → J → ℕ) (w : V → J → ℝ) :
    (∑ ω, ν ω * ∑ v, ∑ j, w v j * (min (k v j) (visits X m ω v) : ℕ)) -
      (∑ v, ∑ j, w v j * poissonCap (k v j) (∑ ω, ν ω * (visits X m ω v : ℝ))) =
    ∑ v, ∑ j, w v j * capDiff ν X m (k v j) v := by
  simp only [capDiff, mul_sub (w _ _),sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp only [mul_left_comm (ν _) (w _ _)]

/-- A family of concave rewards expressed as finite mixtures of capped counts is
bounded by the best deterministic allocation of a Poisson budget. See `thm:reward`. -/
theorem rewardUpper (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (J : Type) [Fintype J] (k : V → J → ℕ) (w : V → J → ℝ),
      (∀ v j, 0 ≤ w v j) → (∀ v, ∑ j, w v j ≤ 1) →
      prob μ (fun ω => ∀ a : V → ℝ, (∀ v, 0 ≤ a v) → ∑ v, a v = m →
        (∑ v, ∑ j, w v j * poissonCap (k v j) (a v)) + ε * Fintype.card V <
          ∑ v, ∑ j, w v j * (min (k v j) (visits X m ω v) : ℕ)) ≤
        Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,n₀,hT⟩ := poissonComparison A ε hA hε
  refine ⟨c,hc,n₀,?_⟩
  intro V Ω _ _ μ X m π P R h hn hm J _ k w hw ht
  by_contra! hbad
  rw [neg_mul] at hbad
  obtain ⟨ν,hν,hs,he⟩ := h.toLaw.condition hbad.le
  let a (v : V) := ∑ ω, ν ω * (visits X m ω v : ℝ)
  have ha (v : V) : 0 ≤ a v := sum_nonneg fun ω _ => mul_nonneg (hν.nonneg ω) (Nat.cast_nonneg _)
  let L := (∑ v, ∑ j, w v j * poissonCap (k v j) (a v)) + ε * Fintype.card V
  let Y (ω : Ω) := ∑ v, ∑ j, w v j * (min (k v j) (visits X m ω v) : ℕ)
  have h1 : L < ∑ ω, ν ω * Y ω :=
    hν.mean_gt fun ω hω => (hs ω hω).2 a ha (visits_mean_total hν X m)
  have h2 (v : V) : ∃ l : ℕ, ∑ j, w v j * capDiff ν X m (k v j) v ≤
      max 0 (capDiff ν X m l v) :=
    dominated_mixture (w v) (k v) (fun l => capDiff ν X m l v) (hw v) (ht v)
  choose l hl using h2
  have h3 := (sum_le_sum (s := univ) (fun v _ => hl v)).trans
    (hT V Ω μ X m π P R h hn hm ν hν (fun ω hω => (hs ω hω).1) he l)
  rw [← mix_expect] at h3
  unfold L Y a at h1
  linarith

end RangeTail
