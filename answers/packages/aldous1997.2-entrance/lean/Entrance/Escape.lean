module

public import Entrance.Trials

/-! The time parameter under convergence of the observed level probabilities. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

variable {I : Type} [Fintype I]

/-- A selected vertex heavier than one prevents a lower-tail observation at one. -/
theorem heavyVertex {x : I → ℝ} {s : ℝ} (hx : ∀ i, 0 ≤ x i) (hs : 0 < s)
    (j : I) (hj : 1 < x j) : massEvent x s (fun z => z ≤ 1) ≤ Real.exp (-(s*x j)) := by
  let g (i : I) := Real.exp (-(s*x i))
  let f (i : I) := if i = j then 0 else 1 - g i
  have hg (i : I) : 0 ≤ g i := (Real.exp_pos _).le
  have hf (i : I) : 0 ≤ f i := by
    unfold f
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hs.le (hx i))))
  have hprod : (∏ i, (f i + g i)) = g j := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    have he : (∏ i ∈ univ.erase j, (f i + g i)) = 1 := by
      apply prod_eq_one
      intro i hi
      simp [f,(mem_erase.mp hi).1]
    simp [he,f]
  rw [Fintype.prod_add] at hprod
  refine le_trans ?_ hprod.le
  unfold massEvent
  apply sum_le_sum
  intro S _
  split
  next h =>
    have hne : j ∉ S := fun hj' =>
      hj.not_ge ((single_le_sum (fun i _ => hx i) hj').trans h)
    have hF : (∏ i ∈ S, f i) = ∏ i ∈ S, (1 - g i) := by
      apply prod_congr rfl
      intro i hi
      simp [f,show i ≠ j from fun h => hne (h ▸ hi)]
    rw [hF]
    exact le_rfl
  next =>
    exact mul_nonneg (prod_nonneg fun i _ => hf i) (prod_nonneg fun i _ => hg i)

private theorem high_tail {x : I → ℝ} {s q Q A K L v : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : 0 < s) (hq : 0 < q) (hQ : q ≤ Q)
    (hA : 0 < A) (hK : 0 < K) (hL : 4*A ≤ L) (hv : 1 ≤ v)
    (hbig : 4*A*(s+Q*L)*Real.exp (2*(K+2)*L^2) ≤ L*v)
    (htr : truncation x v ≤ A*v) :
    massEvent x (s + q*(L*v)) (fun z => L*v < z) ≤ Real.exp (-((K+2)*(L*v)^3)) := by
  let u := L*v
  let r := 2*(K+2)
  let θ := r * u^2
  let a := s + q*u
  have hL' : 0 < L := by linarith
  have hv' : 0 < v := by linarith
  have hu : 0 < u := mul_pos hL' hv'
  have hr : 0 < r := by unfold r; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have ha : 0 < a := by unfold a; positivity
  have he := exponentialTest hx ha.le θ (θ*u) (fun z => u < z)
    (fun _ hz => mul_le_mul_of_nonneg_left hz.le hθ.le)
  have hm := splitMoment I x a θ v hx ha.le hθ.le hv'
  have heq : θ / v^2 = r*L^2 := by
    unfold θ u
    field_simp
  rw [heq] at hm
  refine (he.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have b1 : A*v ≤ u/4 := by unfold u; linarith [mul_le_mul_of_nonneg_right hL hv'.le]
  have b2 : a/v ≤ s+Q*L := by
    rw [div_le_iff₀ hv']
    unfold a u
    nlinarith [mul_le_mul_of_nonneg_right hQ (mul_nonneg hL'.le hv'.le)]
  have b3 : A * (a/v) * Real.exp (r*L^2) ≤ u/4 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b2 hA.le) (Real.exp_pos _).le)
    unfold u r
    linarith
  have b4 : A*v + A*(a/v)*Real.exp (r*L^2) ≤ u/2 := by linarith
  calc
    _ ≤ -(θ*u) + (θ + a*θ*Real.exp (r*L^2)/v^2)*(A*v) :=
      add_le_add_right (mul_le_mul_of_nonneg_left htr (by positivity)) _
    _ = -(θ*u) + θ*(A*v + A*(a/v)*Real.exp (r*L^2)) := by field_simp
    _ ≤ -(θ*u) + θ*(u/2) := by gcongr
    _ = -((K+2)*(L*v)^3) := by unfold θ r u; ring

/-- The fixed-level CDF forces the graph parameter to diverge. See `prop:escape`. -/
theorem escapeTime (I : ℕ → Type) [∀ n, Fintype (I n)] (x : ∀ n, I n → ℝ)
    (s : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (C K : ℝ)
    (hx : ∀ n i, 0 ≤ x n i) (hs : 0 < s) (hq : ∀ n, 0 < q n)
    (hC : 0 < C) (hK : 0 < K)
    (hF : ∀ n u, 0 < u → F n u ≤ massEvent (x n) s (fun z => z ≤ u) ∧
      1 - F n u ≤ massEvent (x n) (s + q n*u) (fun z => u < z))
    (hlim : ∀ u, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (f u)))
    (hsmall : ∀ v : ℝ, 1 ≤ v → Real.exp (-(C*v)) ≤ f (1/v))
    (hlarge : ∀ᶠ u : ℝ in atTop, Real.exp (-(K*u^3)) ≤ 1 - f u) :
    Tendsto q atTop atTop := by
  have hlow (v : ℝ) (hv : 1 ≤ v) : ∀ᶠ n in atTop,
      Real.exp (-((C+1)*v)) ≤ massEvent (x n) s (fun z => z ≤ 1/v) := by
    have hv' : 0 < v := by linarith
    have hu : 0 < 1/v := by positivity
    have h : Real.exp (-((C+1)*v)) < f (1/v) :=
      lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) (hsmall v hv)
    filter_upwards [(hlim _ hu).eventually_const_lt h] with n hn
    exact hn.le.trans (hF n _ hu).1
  let M := max 1 ((C+1)/s)
  have hm : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hM : ∀ᶠ n in atTop, ∀ i, x n i ≤ M := by
    filter_upwards [hlow 1 le_rfl] with n hn i
    by_cases h : x n i ≤ 1
    · exact h.trans (le_max_left _ _)
    simp only [div_one] at hn
    have h' := hn.trans (heavyVertex (hx n) hs i (lt_of_not_ge h))
    rw [Real.exp_le_exp,mul_one] at h'
    exact le_trans ((le_div_iff₀ hs).mpr (by linarith)) (le_max_right _ _)
  let A := 2*(1+s*M)*(C+1+1)/s
  have hA : 0 < A := by unfold A; positivity
  have htr (v : ℝ) (hv : 1 ≤ v) : ∀ᶠ n in atTop, truncation (x n) v ≤ A*v := by
    filter_upwards [hM,hlow v hv] with n hmn hn
    have h := truncationBound _ (x n) s M (C+1) v (hx n) hm hmn hs hv hn
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith
  let L := 4*A
  have hL : 0 < L := by unfold L; positivity
  apply tendsto_atTop.mpr
  intro Q
  have hu : Tendsto (fun v : ℝ => L*v) atTop atTop := tendsto_id.const_mul_atTop hL
  obtain ⟨v,⟨hv,hbig⟩,hf⟩ := (((eventually_ge_atTop 1).and
    (hu.eventually (eventually_ge_atTop (4*A*(s+Q*L)*Real.exp (2*(K+2)*L^2))))).and
    (hu.eventually hlarge)).exists
  have hpos : 0 < L*v := mul_pos hL (by linarith)
  have hlt : Real.exp (-((K+2)*(L*v)^3)) < 1 - f (L*v) := by
    apply lt_of_lt_of_le _ hf
    rw [Real.exp_lt_exp]
    linarith [pow_pos hpos 3]
  have ht := ((hlim _ hpos).const_sub 1).eventually_const_lt hlt
  filter_upwards [ht,htr v hv] with n hn he
  by_contra! h
  exact hn.not_ge ((hF n _ hpos).2.trans
    (high_tail (hx n) hs (hq n) h.le hA hK (le_refl L) hv hbig he))

end Entrance
