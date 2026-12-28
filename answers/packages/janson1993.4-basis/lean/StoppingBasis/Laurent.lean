module

public import StoppingBasis.Descent

@[expose] public section
open Finset Function Matrix
open scoped Classical
noncomputable section

namespace StoppingBasis


/-- An arbitrary scalar multiplying the prime shift. See `lem:scaled`. -/
theorem scaledJump (p M : ℕ) [Fact p.Prime] (hp : 2 < p) (hm : p ≤ M)
    (a b : ℕ → ZMod p) (c : ZMod p)
    (hb : ∀ m, b m = a m + if p ≤ m then c * a (m-p) else 0) :
    primeSum p M b = primeSum p M a - c * a 0 := by
  let u : ℕ → ZMod p := fun m => c * a m
  let v : ℕ → ZMod p := fun m => b m - a m + u m
  have hr : ∀ m, v m = u m + if p ≤ m then u (m-p) else 0 := by
    intro m
    unfold v u
    rw [hb]
    ring
  have hh := primeJump p M hp hm u v hr
  have he : primeSum p M v = primeSum p M b - primeSum p M a + primeSum p M u := by
    unfold primeSum v
    simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [he] at hh
  change _ = _ - c * a 0 at hh
  linear_combination hh

/-- Simultaneous division by a nonzero shift and the square of an operator. See `lem:factor`. -/
theorem linearFactor {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (D : V →ₗ[K] V) (z : K) (hz : z ≠ 0) (f g : V) (he : D f - z • f = D (D g)) :
    ∃ h : V, D (D h) = f ∧ D h - z • h = g := by
  let v := z⁻¹ • (f - D g)
  have hv : D v = f := by
    unfold v
    rw [map_smul, map_sub, ← he, sub_sub_cancel, inv_smul_smul₀ hz]
  let h := z⁻¹ • (v - g)
  have hh : D h = v := by
    unfold h
    rw [map_smul, map_sub, hv]
  refine ⟨h, by rw [hh, hv], ?_⟩
  rw [hh, show z • h = v - g from smul_inv_smul₀ hz _, sub_sub_cancel]

variable {K : Type} [Field K]

def joint (h g : ℤ →₀ K) (t : ℤ) : Finset ℤ :=
  h.support ∪ g.support.image (fun i => i - t)

lemma joint_mem (h g : ℤ →₀ K) (t m : ℤ) :
    m ∈ joint h g t ↔ h m ≠ 0 ∨ g (m+t) ≠ 0 := by
  simp only [joint, mem_union, Finsupp.mem_support_iff, mem_image]
  constructor
  · rintro (e | ⟨j,hj,h⟩)
    · exact Or.inl e
    · right
      rw [show m+t = j by omega]
      exact hj
  · rintro (e | e)
    · exact Or.inl e
    · exact Or.inr ⟨m+t,e,by omega⟩

lemma joint_done (h g : ℤ →₀ K) (t : ℤ) (he : ¬(joint h g t).Nonempty) :
    h = 0 ∧ g = 0 := by
  constructor
  · ext m
    by_contra hm
    exact he ⟨m, (joint_mem h g t m).mpr (Or.inl hm)⟩
  · ext m
    by_contra hm
    apply he
    refine ⟨m-t, (joint_mem h g t _).mpr (Or.inr ?_)⟩
    rw [sub_add_cancel]
    exact hm

lemma low_case (γ z : K) (s : ℤ) (h g : ℤ →₀ K)
    (ha : ∀ j, drift γ s h j + diff γ (diff γ g) j = 0)
    (hb : ∀ j, diff γ g j - z * g j + (h j - h (j-1)) = 0)
    (hγ : ∀ i : ℤ, γ + i ≠ 0) : h = 0 ∧ g = 0 := by
  apply joint_done h g 2
  intro hn
  let m := (joint h g 2).min' hn
  have hm := (joint_mem h g 2 m).mp (min'_mem _ hn)
  have hh (i : ℤ) (hi : i < m) : h i = 0 ∧ g (i+2) = 0 := by
    have h1 : i ∉ joint h g 2 := fun he => (not_le_of_gt hi) (min'_le _ i he)
    simpa [joint_mem] using h1
  have hg (i : ℤ) (hi : i < m+2) : g i = 0 := by
    simpa using (hh (i-2) (by omega)).2
  have h1 := ha (m-2)
  unfold drift diff at h1
  rw [show m-2+1=m-1 by omega, show m-2+2=m by omega, show m-1+1=m by omega,
    show m-1+2=m+1 by omega] at h1
  simp only [(hh (m-1) (by omega)).1, (hh (m-2) (by omega)).1,
    hg m (by omega), hg (m+1) (by omega), mul_zero, sub_zero, zero_sub,
    zero_add, mul_neg, neg_neg] at h1
  have hu : γ + ((m-2:ℤ):K) + 2 ≠ 0 := by
    convert hγ m using 1
    push_cast
    ring
  have hv : γ + (m:K) + 2 ≠ 0 := by
    simpa [← add_assoc] using hγ (m+2)
  have he : g (m+2) = 0 := (mul_eq_zero.mp (mul_eq_zero.mp h1 |>.resolve_left hu)).resolve_left hv
  have h2 := hb m
  simp only [diff, he, hg m (by omega), hg (m+1) (by omega),
    (hh (m-1) (by omega)).1, mul_zero, sub_zero, zero_add] at h2
  simp [h2, he] at hm

lemma high_case [CharZero K] (γ z : K) (hz : z ≠ 0) (s : ℤ) (h g : ℤ →₀ K)
    (ha : ∀ j, drift γ s h j + diff γ (diff γ g) j = 0)
    (hb : ∀ j, diff γ g j - z * g j + (h j - h (j-1)) = 0)
    (i : ℤ) (hγ : γ + i = 0) : h = 0 ∧ g = 0 := by
  apply joint_done h g 1
  intro hn
  let m := (joint h g 1).max' hn
  have hm := (joint_mem h g 1 m).mp (max'_mem _ hn)
  have hh (j : ℤ) (hj : m < j) : h j = 0 ∧ g (j+1) = 0 := by
    have h1 : j ∉ joint h g 1 := fun he => (not_le_of_gt hj) (le_max' _ j he)
    simpa [joint_mem] using h1
  have hg (j : ℤ) (hj : m+1 < j) : g j = 0 := by
    simpa using (hh (j-1) (by omega)).2
  have hv : (1:K) + 2*s + 2*(γ+m) ≠ 0 := by
    rw [show γ = -(i:K) by rw [← eq_neg_iff_add_eq_zero] at hγ; exact hγ]
    exact_mod_cast (show (1:ℤ) + 2*s + 2*(-i+m) ≠ 0 by omega)
  have h1 := ha m
  unfold diff drift at h1
  simp only [(hh (m+1) (by omega)).1, hg (m+1+1) (by omega), hg (m+1+2) (by omega),
    hg (m+2+1) (by omega), hg (m+2+2) (by omega), mul_zero, sub_zero, zero_sub, add_zero,
    neg_eq_zero, mul_eq_zero, hv, false_or] at h1
  have h2 := hb (m+1)
  simp only [diff, hg (m+1+1) (by omega), hg (m+1+2) (by omega),
    (hh (m+1) (by omega)).1, add_sub_cancel_right, h1, mul_zero, sub_zero, zero_sub,
    add_zero, neg_eq_zero, mul_eq_zero, hz, false_or] at h2
  simp [h1,h2] at hm

/-- The lower homogeneous pair vanishes on each exponent class. See `lem:tail`. -/
theorem noTail {K : Type} [Field K] [CharZero K] (γ z : K) (hz : z ≠ 0)
    (s : ℤ) (h g : ℤ →₀ K)
    (ha : ∀ j, drift γ s h j + diff γ (diff γ g) j = 0)
    (hb : ∀ j, diff γ g j - z * g j + (h j - h (j-1)) = 0) :
    h = 0 ∧ g = 0 := by
  by_cases he : ∀ i : ℤ, γ + i ≠ 0
  · exact low_case γ z s h g ha hb he
  push Not at he
  exact high_case γ z hz s h g ha hb he.choose he.choose_spec

/-- A finite Laurent series cannot map to a nonzero constant. See `lem:constant`. -/
theorem noConstant {K : Type} [Field K] (a : ℤ → K) (ha : ∀ j, a j ≠ 0)
    (v : ℤ →₀ K) (c : K)
    (he : ∀ j, a j * v j - v (j+1) = if j = 0 then c else 0) :
    v = 0 ∧ c = 0 := by
  have hv : v = 0 := by
    by_contra h
    have hn := Finsupp.support_nonempty_iff.mpr h
    let m := v.support.min' hn
    let n := v.support.max' hn
    have hm : v m ≠ 0 := Finsupp.mem_support_iff.mp (min'_mem _ hn)
    have hn' : v n ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ hn)
    have low : v (m-1) = 0 := by
      by_contra h1
      have : m ≤ m-1 := min'_le _ _ (Finsupp.mem_support_iff.mpr h1)
      omega
    have high : v (n+1) = 0 := by
      by_contra h1
      have : n+1 ≤ n := le_max' _ _ (Finsupp.mem_support_iff.mpr h1)
      omega
    have h1 := he (m-1)
    have h2 := he n
    have hl : m-1 = 0 := by
      by_contra h3
      simp [h3, low, hm] at h1
    have hr : n = 0 := by
      by_contra h3
      simp [h3, high, ha, hn'] at h2
    have : m ≤ n := min'_le _ _ (max'_mem _ hn)
    omega
  refine ⟨hv, ?_⟩
  simpa [hv] using (he 0).symm

end StoppingBasis
