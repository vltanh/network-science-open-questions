module

public import RangeTail.Range

@[expose] public section
open Finset
open Real (exp exp_pos exp_add exp_neg)
open scoped Classical
noncomputable section

namespace RangeTail

lemma x_cdf_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : x * cdf k x ≤ k := by
  calc
    _ = ∑ j ∈ range k, (j+1:ℝ) * atom (j+1) x := by
      simp only [atom_rec, ← mul_sum]
      rfl
    _ ≤ ∑ j ∈ range k, (k:ℝ) * atom (j+1) x := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (atom_nonneg _ hx)
      exact_mod_cast mem_range.mp hj
    _ ≤ (k:ℝ) * 1 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := cdf_le_one (k+1) hx
      change (∑ j ∈ range (k+1), atom j x) ≤ 1 at h
      rw [sum_range_succ'] at h
      linarith [atom_nonneg 0 hx]
    _ = _ := mul_one _

lemma x_shortage_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : x * shortage k x ≤ (k:ℝ)^2 := by
  rw [shortage,mul_sum]
  calc
    _ ≤ ∑ _ ∈ range k, (k:ℝ) := by
      refine sum_le_sum fun j hj => (x_cdf_le _ hx).trans ?_
      exact_mod_cast mem_range.mp hj
    _ = _ := by simp [sq]

lemma poissonCap_parameter_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    poissonCap k x ≤ poissonCap k y := by
  unfold poissonCap
  linarith [shortage_tangent k (hx.trans hxy) hx,
    mul_nonneg (cdf_nonneg k (hx.trans hxy)) (sub_nonneg.mpr hxy)]

lemma poissonCap_dilate (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxk : x ≤ k) :
    x * poissonCap k k ≤ k * poissonCap k x := by
  have h0 := shortage_tangent k hx le_rfl
  have hk := shortage_tangent k hx (Nat.cast_nonneg k)
  rw [shortage_parameter_zero] at h0
  unfold poissonCap
  linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hxk),
    mul_le_mul_of_nonneg_left hk hx]

lemma relative_height {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (k : ℕ) (x : ℝ), 0 ≤ x →
      (1+ε) * poissonCap k x < k → (1+ε) * poissonCap k x < x →
      x ≤ A ∧ ε^2/(1+ε) ≤ ε * poissonCap k x := by
  obtain ⟨K,hK⟩ := gap_large (show 0 < ε/(1+ε) by positivity)
  let A := 1 + ((K:ℝ)*(1+ε))/ε
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A,hA,?_⟩
  intro k x hx hk h
  have hk1 : 0 < k := by
    by_contra! h'
    simp [show k = 0 by omega,poissonCap] at hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  have hε' : 0 < 1+ε := by positivity
  have hs : ε < x := by
    by_contra! h'
    have h1 := poissonCap_mono hx hk1
    rw [poissonCap_one] at h1
    have h2 := sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_nonpos.mpr hx))
    rw [Real.exp_zero] at h2
    linarith [profile_linear x, mul_le_mul_of_nonneg_left h1 hε'.le,
      mul_le_mul_of_nonneg_right h' h2]
  have hb : k ≤ K := by
    by_contra! h'
    have hg := hK k h' k k hk0.le
    simp only [gap, min_self, sub_self, mul_zero, add_zero] at hg
    have hh : (k:ℝ) ≤ (1+ε) * poissonCap k k := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε'] at hg
      linarith
    rcases le_total x (k:ℝ) with hxk | hkx
    · linarith [mul_le_mul_of_nonneg_left (poissonCap_dilate k hx hxk) hε'.le,
        mul_le_mul_of_nonneg_left hh hx, mul_lt_mul_of_pos_left h hk0]
    · exact (not_le_of_gt hk) (hh.trans
        (mul_le_mul_of_nonneg_left (poissonCap_parameter_mono k hk0.le hkx) hε'.le))
  constructor
  · have h2 : x * ε ≤ (K:ℝ)*(1+ε) := by
      unfold poissonCap at hk
      apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hε'.le)
      apply (mul_le_mul_iff_right₀ hk0).mp
      linarith [mul_le_mul_of_nonneg_left (x_shortage_le k hx) hε'.le,
        mul_le_mul_of_nonneg_left hk.le hx]
    unfold A
    linarith [(le_div_iff₀ hε).mpr h2]
  · have h2 := (poissonCap_parameter_mono 1 hε.le hs.le).trans (poissonCap_mono hx hk1)
    rw [poissonCap_one] at h2
    rw [div_le_iff₀ hε']
    have h3 := (profile_linear ε).trans (mul_le_mul_of_nonneg_left h2 hε'.le)
    linarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- Every prefix and every common cap obey the same relative estimate. See `prop:relative`. -/
theorem relativeCaps (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, ∃ k : ℕ,
        (1 + ε) * Fintype.card V * poissonCap k ((m : ℝ) / Fintype.card V) <
          ∑ v, (min k (visits X m ω v) : ℕ)) ≤ Real.exp (-c * Fintype.card V) := by
  obtain ⟨A,hA,hF⟩ := relative_height hε
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨c,hc,N,hT⟩ := commonCap A (ε^2/(1+ε)) hA (by positivity)
  refine ⟨c,hc,max N 1,?_⟩
  intro V Ω _ _ μ X T π P R h hn
  let n := (Fintype.card V : ℝ)
  have hn0 : 0 < n := Nat.cast_pos.mpr (max_le_iff.mp hn).2
  let m := min T ⌊A*n⌋₊
  have hm : (m:ℝ) ≤ A*n :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  apply le_trans _ (hT V Ω μ X m π P R (h.shorten (min_le_left _ _))
    (max_le_iff.mp hn).1 hm)
  apply h.toLaw.prob_mono
  rintro ω ⟨i,hi,k,hbad⟩
  let x := (i:ℝ)/n
  let C := (∑ v, min k (visits X i ω v) : ℕ)
  have hc1 : (C:ℝ) ≤ n*k := by
    have h1 : C ≤ ∑ _ : V, k := sum_le_sum fun v _ => min_le_left _ _
    simp only [sum_const, card_univ, smul_eq_mul] at h1
    unfold n
    exact_mod_cast h1
  have hc2 : (C:ℝ) ≤ n*x := by
    unfold x
    rw [mul_div_cancel₀ _ hn0.ne']
    have h2 : C ≤ i := (sum_le_sum fun v _ => min_le_right k (visits X i ω v)).trans_eq
      (visits_sum X i ω)
    exact_mod_cast h2
  have h3 : n * ((1+ε) * poissonCap k x) < C := by
    change (1+ε)*n*poissonCap k x < C at hbad
    linarith
  obtain ⟨htu,hsl⟩ := hF k x (by unfold x; positivity)
    ((mul_lt_mul_iff_right₀ hn0).mp (h3.trans_le hc1))
    ((mul_lt_mul_iff_right₀ hn0).mp (h3.trans_le hc2))
  refine ⟨i,le_min hi (Nat.le_floor ((div_le_iff₀ hn0).mp htu)),k,?_⟩
  change n * poissonCap k x + _ * n < C
  linarith [mul_le_mul_of_nonneg_left hsl hn0.le]

/-- Exponential range comparison at every observation time. See `thm:aldous`. -/
theorem aldous (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,N,hT⟩ := relativeCaps ε hε
  refine ⟨c,hc,N,?_⟩
  intro V Ω _ _ μ X T π P R h hn
  apply le_trans _ (hT V Ω μ X T π P R h hn)
  apply h.toLaw.prob_mono
  rintro ω ⟨i,hi,hbad⟩
  refine ⟨i,hi,1,?_⟩
  rwa [← discovered_eq,poissonCap_one,← neg_div]

/-- Conditional range comparison at every initial state of sufficient stationary mass. -/
theorem aldousStart (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V → ∀ x : V, Real.exp (-c * Fintype.card V) ≤ π x →
      prob μ (fun ω => X 0 ω = x ∧ ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        π x * Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,N,hT⟩ := aldous ε hε
  refine ⟨c/2,by positivity,N,?_⟩
  intro V Ω _ _ μ X T π P R h hn x hx
  apply le_trans (h.toLaw.prob_mono (fun ω he => he.2))
  apply (hT V Ω μ X T π P R h hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

lemma polynomial_mass {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → exp (-c*n) ≤ 1 / (n:ℝ)^2 := by
  obtain ⟨N,hN,h⟩ := absorb_square zero_le_one hc
  refine ⟨N,hN,?_⟩
  intro n hn
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN hn)
  rw [neg_mul,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (h n hn)
  gcongr
  linarith

/-- Aldous's Conjecture 14 for the uniform stationary law, conditioned on any fixed start. -/
theorem aldousSymmetric (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (P : V → V → ℝ),
      Walk μ X T (fun _ => 1 / Fintype.card V) P (fun _ => False) →
      n₀ ≤ Fintype.card V → ∀ x : V,
      prob μ (fun ω => X 0 ω = x ∧ ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        (1 / Fintype.card V : ℝ) * Real.exp (-c * Fintype.card V) := by
  obtain ⟨c,hc,N,hT⟩ := aldousStart ε hε
  obtain ⟨N',hN',hS⟩ := polynomial_mass hc
  refine ⟨c,hc,max N N',?_⟩
  intro V Ω _ _ μ X T P h hn x
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hN'.trans hn2
  apply hT V Ω μ X T _ P _ h hn1 x
  apply (hS _ hn2).trans
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith

end RangeTail
