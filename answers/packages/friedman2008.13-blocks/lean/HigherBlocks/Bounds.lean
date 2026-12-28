module

public import HigherBlocks.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HigherBlocks

private theorem massN {V : Type} [Fintype V] (p x : V → ℝ) (hp : probability p) :
    0 ≤ mass p x := by
  unfold mass
  refine sum_nonneg fun i _ => ?_
  split
  · exact hp.1 i
  · exact le_rfl

private theorem massPair {V : Type} [Fintype V] (p x : V → ℝ) (hp : probability p) :
    mass p x + mass p (-x) ≤ 1 := by
  unfold mass
  rw [← sum_add_distrib, ← hp.2]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.neg_apply]
  split_ifs <;> linarith [hp.1 i]

private theorem enN {V : Type} [Fintype V] (p x : V → ℝ) (hp : probability p) :
    0 ≤ en p x := by
  exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)

private theorem capN {V : Type} [Fintype V] (p x : V → ℝ) (β : ℝ)
    (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1) : 0 ≤ cap p β x :=
  add_nonneg hb (mul_nonneg (sub_nonneg.mpr hu) (massN p x hp))

/-- Control the mean of the positive part by its energy and support. See `lem:support`. -/
theorem support {V : Type} [Fintype V] (p x : V → ℝ) (hp : probability p) :
    av p (up x) ^ 2 ≤ mass p x * en p (up x) := by
  let f (i : V) := if 0 < x i then Real.sqrt (p i) else 0
  let g (i : V) := Real.sqrt (p i) * up x i
  have h0 (i : V) : f i * g i = p i * up x i := by
    unfold f g
    split
    · rw [← mul_assoc, ← sq, Real.sq_sqrt (hp.1 i)]
    · rename_i h
      simp [up, max_eq_right (not_lt.mp h)]
  have h1 (i : V) : (f i)^2 = if 0 < x i then p i else 0 := by
    unfold f
    split <;> simp [Real.sq_sqrt (hp.1 i)]
  have h2 (i : V) : (g i)^2 = p i * (up x i)^2 := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (hp.1 i)]
  simpa only [av, mass, en, h0, h1, h2] using sum_mul_sq_le_sq_mul_sq univ f g

/-- Pass from a centered bound to an uncentered quadratic estimate. See `lem:ellipse`. -/
theorem ellipse (a b u v z β : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ β)
    (hz : (z-a*b)^2 ≤ β^2 * u * v) :
    z^2 ≤ (a^2 + β*u) * (b^2 + β*v) := by
  have h0 := mul_le_mul_of_nonneg_left hz (sq_nonneg (2*a*b))
  have h1 : 2*a*b*(z-a*b) ≤ β*(a^2*v+b^2*u) := by
    by_contra! h
    have h2 : 0 ≤ β*(a^2*v+b^2*u) := by positivity
    have h3 := mul_self_lt_mul_self h2 h
    nlinarith only [h3, h0, sq_nonneg (β*(a^2*v-b^2*u))]
  nlinarith only [h1, hz]

private theorem avBound {V : Type} [Fintype V] (p x : V → ℝ) (β : ℝ)
    (hp : probability p) (hu : β ≤ 1) :
    0 ≤ en p (up x) - (av p (up x))^2 ∧
    (av p (up x))^2 + β * (en p (up x) - (av p (up x))^2)
       ≤ cap p β x * en p (up x) := by
  have h := support p x hp
  have hx : mass p x ≤ 1 := by linarith [massPair p x hp, massN p (-x) hp]
  refine ⟨sub_nonneg.mpr (h.trans (mul_le_of_le_one_left (enN p (up x) hp) hx)), ?_⟩
  unfold cap
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]

/-- Bound the matrix form on positive parts by the two support factors. See `thm:mixing`. -/
theorem mixingBound {V : Type} [Fintype V] (p : V → ℝ) (T : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (x y : V → ℝ) :
    (form p T (up y) (up x))^2 ≤
      (cap p β y * en p (up y)) * (cap p β x * en p (up x)) := by
  obtain ⟨hx,hx'⟩ := avBound p x β hp hu
  obtain ⟨hy,hy'⟩ := avBound p y β hp hu
  apply (ellipse _ _ _ _ _ β hy hx hb (hm (up y) (up x))).trans
  exact mul_le_mul hy' hx' (by positivity)
    (mul_nonneg (capN p y β hp hb hu) (enN p (up y) hp))

/-- Transport the positive part of a real phase through a dominated matrix. See `thm:phase`. -/
theorem phase {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β r : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (hr : 0 ≤ r)
    (x y : V → ℝ) (he : ∀ i, r * y i = act C x i) :
    r^2 * en p (up y) ≤ cap p β y * cap p β x * en p (up x) := by
  have ht (i j : V) : 0 ≤ T i j := (hc i j).1.trans (hc i j).2
  have hf (i : V) : r * up y i ≤ act T (up x) i := by
    rw [up, mul_max_of_nonneg _ _ hr, mul_zero, he]
    refine max_le (sum_le_sum fun j _ => ?_) (sum_nonneg fun j _ =>
      mul_nonneg (ht i j) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left (le_max_left (x j) 0) (hc i j).1).trans
      (mul_le_mul_of_nonneg_right (hc i j).2 (le_max_right _ _))
  have h1 : r * en p (up y) ≤ form p T (up y) (up x) := by
    unfold en form
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ = p i * up y i * (r * up y i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf i)
        (mul_nonneg (hp.1 i) (le_max_right _ _))
  have hn := enN p (up y) hp
  rcases hn.eq_or_lt with hy | hy
  · rw [← hy, mul_zero]
    exact mul_nonneg (mul_nonneg (capN p y β hp hb hu) (capN p x β hp hb hu))
      (enN p (up x) hp)
  apply le_of_mul_le_mul_right _ hy
  nlinarith only [(pow_le_pow_left₀ (mul_nonneg hr hn) h1 2).trans
    (mixingBound p T β hp hb hu hm x y)]

/-- Bound the product of the support factors of the two signs. See `lem:split`. -/
theorem splitCap {V : Type} [Fintype V] (p x : V → ℝ) (β : ℝ)
    (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1) :
    cap p β x * cap p β (-x) ≤ ((1+β)/2)^2 := by
  have h1 : cap p β x + cap p β (-x) ≤ 1+β := by
    unfold cap
    nlinarith only [mul_le_mul_of_nonneg_left (massPair p x hp) (sub_nonneg.mpr hu)]
  have h0 := add_nonneg (capN p x β hp hb hu) (capN p (-x) β hp hb hu)
  nlinarith only [pow_le_pow_left₀ h0 h1 2, sq_nonneg (cap p β x - cap p β (-x))]

/-- Control a phase multiplier by the contraction on centered functions. See `thm:separation`. -/
theorem separation {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β r : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (hr : 0 ≤ r)
    (x y : V → ℝ) (he : ∀ i, r * y i = act C x i)
    (hy : 0 < balance p y) (hx : balance p x ≤ balance p y) :
    r ≤ (1+β)/2 := by
  have he' (i : V) : r * (-y) i = act C (-x) i := by simp [act, he]
  have h1 := phase p T C β r hp hb hu hm hc hr x y he
  have h2 := phase p T C β r hp hb hu hm hc hr (-x) (-y) he'
  let b := (1+β)/2
  have h3 : (r^2)^2 * balance p y ≤ (b^2)^2 * balance p y := by
    calc
      _ = (r^2 * en p (up y)) * (r^2 * en p (up (-y))) := by unfold balance; ring
      _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) (enN _ _ hp))
        (mul_nonneg (mul_nonneg (capN p y β hp hb hu) (capN p x β hp hb hu))
          (enN p (up x) hp))
      _ = (cap p β x * cap p β (-x)) * (cap p β y * cap p β (-y)) * balance p x := by
        unfold balance
        ring
      _ ≤ (b^2 * b^2) * balance p y := by
        exact mul_le_mul (mul_le_mul (splitCap p x β hp hb hu) (splitCap p y β hp hb hu)
          (mul_nonneg (capN p y β hp hb hu) (capN p (-y) β hp hb hu)) (sq_nonneg _))
          hx (mul_nonneg (enN _ _ hp) (enN _ _ hp)) (by positivity)
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_right h3 hy
  change r ≤ b
  by_contra! h
  have h0 : 0 ≤ b := by unfold b; positivity
  have h5 : b^2 < r^2 := by nlinarith only [mul_self_lt_mul_self h0 h]
  nlinarith only [h4, mul_self_lt_mul_self (sq_nonneg _) h5]

end HigherBlocks
