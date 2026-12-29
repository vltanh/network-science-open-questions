module

public import RangeTail.Forward
public import RangeTail.Reverse

@[expose] public section
open Finset
open Real (exp exp_pos exp_add exp_le_exp add_one_le_exp)
open scoped Classical
noncomputable section

namespace RangeTail

variable {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
  {π : V → ℝ} {P : V → V → ℝ} {R : ℕ → Prop} {m K U : ℕ}
  {A n ρ δ : ℝ} {q : ℕ → ℝ}

private def atLag (X : ℕ → Ω → V) (π : V → ℝ) (P : V → V → ℝ)
    (R : ℕ → Prop) (δ : ℝ) (q : ℕ → ℝ) (u : ℕ) : Forecast V Ω :=
  ⟨X,π,P,R,u,q u * δ⟩

omit [Fintype Ω] in
private lemma lag_choice (hU : 0 < U) (hn : 0 < n) (hm : (m : ℝ) ≤ A*n)
    (hbudget : (2*U : ℕ) ≤ ρ*n)
    (hs : K*A + 1 < ρ * ∑ u ∈ Icc 1 U, q u * δ)
    (ht : ∀ u > 0, Scale A ρ K u δ (q u))
    (ω : Ω) (hb : ∀ u ∈ Icc 1 U,
      ¬ (atLag X π P R δ q u).highBackward m K ((1/(U : ℝ))*n) ω) :
    ∃ u ∈ Icc 1 U,
      ∑ i ∈ range m, (discarded X (atLag X π P R δ q u).keep m K i ω : ℝ) ≤ 2*ρ*n := by
  let S := Icc 1 U
  let L := 1/(U : ℝ)*n
  let H (u : ℕ) := ∑ i ∈ range m, (atLag X π P R δ q u).heavy m K i ω
  have hu : ∑ u ∈ S, (q u * δ) * H u ≤ (K*A + 1)*n := by
    have h1 (u : ℕ) (hu : u ∈ S) : (q u * δ) * H u ≤
        L + ∑ i ∈ range m, (charge X m K u i ω : ℝ) :=
      (atLag X π P R δ q u).backward_good m K L ω (hb u hu)
    have h2 : (∑ u ∈ S, ∑ i ∈ range m, (charge X m K u i ω : ℝ)) ≤ (m : ℝ)*K := by
      exact_mod_cast charge_sum X m K S ω
    have h3 : S.card = U := by simp [S]
    apply (sum_le_sum h1).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,h3,
      show (U:ℝ)*L = n by unfold L; field_simp]
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) K)]
  have hex : ∃ u ∈ S, H u ≤ ρ*n := by
    by_contra! h'
    have hl : (∑ u ∈ S, q u * δ) * (ρ*n) ≤ ∑ u ∈ S, q u * δ * H u := by
      rw [sum_mul]
      apply sum_le_sum
      intro u hu
      have hu' := ht u (mem_Icc.mp hu).1
      exact mul_le_mul_of_nonneg_left (h' u hu).le (mul_nonneg hu'.qpos.le hu'.delta.le)
    unfold S at hl hu
    linarith [mul_lt_mul_of_pos_right hs hn]
  obtain ⟨u,hu',h3⟩ := hex
  refine ⟨u,hu',?_⟩
  have h4 : ((2*u : ℕ) : ℝ) ≤ ((2*U : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (mem_Icc.mp hu').2
  apply ((atLag X π P R δ q u).discard_bound m K ω).trans
  change ((2*u : ℕ) : ℝ) + H u ≤ 2*ρ*n
  linarith

lemma rate_pos (hA : 1 ≤ A) (hr : 0 < ρ) (hU : 0 < U) : 0 < rate A ρ U := by
  have ha : 0 < A := by linarith
  unfold rate
  positivity

lemma rate_mono (hA : 1 ≤ A) (ρ : ℝ) {u : ℕ} (hu : 0 < u) (huU : u ≤ U) :
    rate A ρ U ≤ rate A ρ u := by
  have ha : 0 < A := by linarith
  unfold rate
  gcongr

lemma Law.small_union {I : Type} (hμ : Law μ) {n c B : ℝ} (S : Finset I) (E : I → Ω → Prop)
    (hS : (S.card : ℝ) * B ≤ c*n)
    (he : ∀ i ∈ S, prob μ (E i) ≤ B * exp (-(2*c)*n)) :
    prob μ (fun ω => ∃ i ∈ S, E i ω) ≤ exp (-c*n) := by
  apply (hμ.prob_exists S E).trans
  apply (sum_le_sum he).trans
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (show (S.card : ℝ) * B ≤ exp (c*n) by
    linarith [add_one_le_exp (c*n)]) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

private lemma bounded_lags (h : Walk μ X m π P R)
    (hA : 1 ≤ A) (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hU : 0 < U)
    (hs : K*A + 1 < ρ * ∑ u ∈ Icc 1 U, q u * δ)
    (ht : ∀ u > 0, Scale A ρ K u δ (q u))
    {c : ℝ} (hc1 : 2*c ≤ rate A ρ U / 2) (hc2 : 2*c ≤ rate A (1/U) U)
    (hn : 1 ≤ n) (hcard : (Fintype.card V : ℝ) = n) (hm : (m : ℝ) ≤ A*n)
    (hbudget : ((2*U : ℕ) : ℝ) ≤ ρ*n) (hS : (U : ℝ)*2 ≤ c*n)
    (k : V → ℕ) (a w : V → ℝ)
    (hk : ∀ v, k v ≤ K) (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) :
    prob μ (fun ω => 6*ρ*n < excess X m k a w ω) ≤ exp (-c*n) := by
  let s := atLag X π P R δ q
  let F (u : ℕ) := (s u).highForward k a w m (q u) (ρ*n)
  let B (u : ℕ) := (s u).highBackward m K ((1/(U : ℝ))*n)
  let E (u : ℕ) (ω : Ω) := F u ω ∨ B u ω
  have hn0 : 0 < n := by linarith
  have hE (u : ℕ) (hu : u ∈ Icc 1 U) : prob μ (E u) ≤ 2 * exp (-(2*c)*n) := by
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
    have hu' := ht u hu1
    have hf : prob μ (F u) ≤ exp (-(2*c)*n) := by
      apply ((s u).forward_tail h hA hr hr1 hn hcard hm hu' rfl k ha hw).trans
      rw [exp_le_exp]
      change -rate A ρ u * n / 2 ≤ _
      linarith [mul_le_mul_of_nonneg_right
        (hc1.trans (div_le_div_of_nonneg_right (rate_mono hA ρ hu1 hu2) (by norm_num))) hn0.le]
    have hb : prob μ (B u) ≤ exp (-(2*c)*n) := by
      have h1 : (1 : ℝ) / U ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast hU
      apply ((s u).backward_tail h K hu1 (mul_nonneg hu'.qpos.le hu'.delta.le)
        hu'.clip hA hm (by positivity) h1).trans
      rw [exp_le_exp]
      change -rate A (1/U) u * n ≤ _
      linarith [mul_le_mul_of_nonneg_right (hc2.trans (rate_mono hA (1/U) hu1 hu2)) hn0.le]
    exact (h.toLaw.prob_union (F u) (B u)).trans (by linarith)
  apply le_trans _ (h.toLaw.small_union (Icc 1 U) E (by simpa using hS) hE)
  apply h.toLaw.prob_mono
  intro ω he
  by_contra! hbad
  have hb (u : ℕ) (hu : u ∈ Icc 1 U) : ¬ B u ω := fun h' => hbad u hu (Or.inr h')
  obtain ⟨u,hu,hL⟩ := lag_choice (π := π) (P := P) (R := R) (X := X)
    hU hn0 hm hbudget hs ht ω hb
  have hf : ¬ F u ω := fun h' => hbad u hu (Or.inl h')
  exact not_lt_of_ge ((s u).forward_good h hcard hm hr (ht u (mem_Icc.mp hu).1) rfl
    hk ha hw ω hL hf) he

/-- Exponential upper tail with a fixed bound on the local caps. -/
theorem boundedTangent (A ε : ℝ) (K : ℕ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (k : V → ℕ) (a w : V → ℝ), (∀ v, k v ≤ K) →
      (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      prob μ (fun ω => ε * Fintype.card V < excess X m k a w ω) ≤
        exp (-c * Fintype.card V) := by
  let ρ := min (ε/6) 1
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr1 : ρ ≤ 1 := min_le_right _ _
  have he : 6 * ρ ≤ ε := by linarith [show ρ ≤ ε/6 from min_le_left _ _]
  obtain ⟨δ,q,U,hU,hs,ht⟩ := scales hA hr K
  let c := min (rate A ρ U / 2) (rate A (1/U) U) / 2
  have hc : 0 < c := by
    have h1 := rate_pos hA hr hU
    have h2 := rate_pos hA (show 0 < (1 : ℝ)/U by positivity) hU
    unfold c
    positivity
  have hc1 : 2*c ≤ rate A ρ U / 2 := by
    unfold c
    linarith [min_le_left (rate A ρ U / 2) (rate A (1/U) U)]
  have hc2 : 2*c ≤ rate A (1/U) U := by
    unfold c
    linarith [min_le_right (rate A ρ U / 2) (rate A (1/U) U)]
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (1 + 2*U/ρ + 2*U/c)
  refine ⟨c,hc,n₀,?_⟩
  intro V Ω _ _ μ X m π P R h hn hm k a w hk ha hw
  let n := (Fintype.card V : ℝ)
  have hn' : (n₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : 1 ≤ n := by
    linarith [show 0 ≤ 2*(U : ℝ)/ρ by positivity, show 0 ≤ 2*(U : ℝ)/c by positivity]
  have hbudget : ((2*U : ℕ) : ℝ) ≤ ρ*n := by
    have hl : 2*(U : ℝ)/ρ ≤ n := by linarith [show 0 ≤ 2*(U : ℝ)/c by positivity]
    push_cast
    linarith [(div_le_iff₀ hr).mp hl]
  have hS : (U : ℝ)*2 ≤ c*n := by
    have hl : 2*(U : ℝ)/c ≤ n := by linarith [show 0 ≤ 2*(U : ℝ)/ρ by positivity]
    linarith [(div_le_iff₀ hc).mp hl]
  apply le_trans _ (bounded_lags h hA hr hr1 hU hs ht hc1 hc2 hn1 rfl hm hbudget hS
    k a w hk ha hw)
  exact h.toLaw.prob_mono fun ω hω =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) hω

@[simp] lemma gap_zero (x : ℕ) (a : ℝ) : gap 0 a x = 0 := by
  simp [gap,poissonCap]

omit [Fintype Ω] in
lemma truncate_caps (X : ℕ → Ω → V) (m : ℕ) (k : V → ℕ) (a w : V → ℝ)
    (ha : ∀ v, 0 ≤ a v) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (hδ : 0 < δ) (hk : ∀ j > K, ∀ (x : ℕ) (b : ℝ), 0 ≤ b → gap j b x ≤ δ*x) (ω : Ω) :
    excess X m k a w ω ≤ excess X m (fun v => if k v ≤ K then k v else 0) a w ω +
      δ * m := by
  have hl (v : V) : w v * gap (k v) (a v) (visits X m ω v) ≤
      w v * gap (if k v ≤ K then k v else 0) (a v) (visits X m ω v) +
      δ * (visits X m ω v : ℝ) := by
    by_cases h : k v ≤ K
    · simp [h]; positivity
    · simp only [h, ite_false, gap_zero, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_left (hk (k v) (not_le.mp h) _ _ (ha v)) (hw v).1).trans
        (mul_le_of_le_one_left (by positivity) (hw v).2)
  have hs := sum_le_sum (s := univ) fun v _ => hl v
  rw [sum_add_distrib, ← mul_sum, visits_sum_real] at hs
  exact hs

/-- Exponential tangent comparison for arbitrary vertex caps. See `thm:tangent`. -/
theorem poissonTangent (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (k : V → ℕ) (a w : V → ℝ), (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      prob μ (fun ω => ε * Fintype.card V < excess X m k a w ω) ≤
        Real.exp (-c * Fintype.card V) := by
  have ha : 0 < A := by linarith
  let δ := ε / (2*A)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := gap_large hδ
  obtain ⟨c,hc,n₀,ht⟩ := boundedTangent A (ε/2) K hA (by positivity)
  refine ⟨c,hc,n₀,?_⟩
  intro V Ω _ _ μ X m π P R h hn hm k a w hA' hw
  let k' (v : V) := if k v ≤ K then k v else 0
  have hk : ∀ v, k' v ≤ K := fun v => by unfold k'; split <;> omega
  apply le_trans _ (ht V Ω μ X m π P R h hn hm k' a w hk hA' hw)
  apply h.toLaw.prob_mono
  intro ω hω
  have h1 : excess X m k a w ω ≤ excess X m k' a w ω + δ*m :=
    truncate_caps X m k a w hA' hw hδ hK ω
  have h2 : δ*m ≤ ε/2 * Fintype.card V := by
    apply (mul_le_mul_of_nonneg_left hm hδ.le).trans_eq
    unfold δ
    field_simp
  linarith

end RangeTail
