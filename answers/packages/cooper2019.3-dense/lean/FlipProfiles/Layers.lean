module

public import FlipProfiles.Drift

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FlipProfiles

/-- Pathwise discounted lower estimate, `lem:lower`. -/
theorem lower (x z : ℕ → ℝ) (q b : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, q*x i - (1-q)*b + z i ≤ x (i+1)) (t : ℕ) :
    q^t*x 0 - (1-q^t)*b + noise q z t ≤ x t := by
  induction t with
  | zero => simp [noise]
  | succ t ih =>
    rw [pow_succ, noise]
    linarith only [mul_le_mul_of_nonneg_left ih hq, h t]

/-- Fluctuation energy for discounted innovations, `lem:fluctuation`. -/
theorem fluctuation {I : Type} [Fintype I] (p : I → ℝ) (z : I → ℕ → ℝ)
    (q v : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hv : 0 ≤ v)
    (ho : ∀ t, ∑ i, p i * noise q (z i) t * z i t = 0)
    (hb : ∀ t, ∑ i, p i * (z i t)^2 ≤ v) (t : ℕ) :
    (1-q) * (∑ i, p i * (noise q (z i) t)^2) ≤ v := by
  induction t with
  | zero => simpa [noise] using hv
  | succ t ih =>
    have expn (i : I) : p i * (noise q (z i) (t+1))^2 =
        q^2 * (p i*(noise q (z i) t)^2) + 2*q * (p i*noise q (z i) t*z i t)
          + p i * (z i t)^2 := by rw [noise]; ring
    simp only [expn, sum_add_distrib, ← mul_sum, ho, mul_zero, add_zero]
    have r := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
    have f := mul_le_mul_of_nonneg_left (hb t) (sub_nonneg.mpr hu)
    linarith only [r, f, mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq hu) hv]

/-- Successful walks in a matching complement, `lem:witness`. -/
theorem witness {V : Type} (M : V → V) (hi : Function.Involutive M)
    (hf : ∀ x, M x ≠ x) (a b c w : V) (h : adj M a b) :
    legal M a b c w ↔ c = M a ∧ w = M b := by
  constructor
  · intro l
    rcases l with ⟨_, _, _, hac, hbw, _, hp, hq⟩
    exact ⟨(by_contra fun he => hp ⟨hac, Ne.symm he⟩),
      (by_contra fun he => hq ⟨hbw, Ne.symm he⟩)⟩
  · rintro ⟨rfl, rfl⟩
    have ham : a ≠ M b := by
      intro e
      exact h.2 ((congrArg M e).trans (hi b))
    have hm : M a ≠ M b := fun e => h.1 (hi.injective e)
    exact ⟨h, ⟨Ne.symm h.2, Ne.symm hm⟩, ⟨hm, fun e => ham ((hi a).symm.trans e)⟩,
      Ne.symm (hf a), Ne.symm (hf b), ham, fun e => e.2 rfl, fun e => e.2 rfl⟩

/-- Upper bound from the transposition recurrence, `lem:class`. -/
theorem classSum (A : ℕ → ℝ) (k n : ℕ) (h0 : A 0 ≤ 0)
    (hs : ∀ m : ℕ, m ≤ n → 0 < m → ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ r ≤ k ∧
      A m ≤ (r:ℝ)*((r:ℝ)-1)/2 - ((m:ℝ)-r) + A (m-r)) :
    A n ≤ (n:ℝ)*((k:ℝ)-1)/2 := by
  suffices ∀ m ≤ n, A m ≤ (m:ℝ)*((k:ℝ)-1)/2 from this n le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h : m = 0
    · subst m
      simpa using h0
    obtain ⟨r, hr, hrm, hrk, ha⟩ := hs m hm (Nat.pos_of_ne_zero h)
    have aux := ih (m-r) (by omega) (by omega)
    rw [Nat.cast_sub hrm] at aux
    have h₁ : (r:ℝ) ≤ m := by exact_mod_cast hrm
    have h₂ : (r:ℝ) ≤ k := by exact_mod_cast hrk
    nlinarith only [aux, ha, h₁, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r)]

/-- Spectral enclosure from a maximal coefficient, `lem:layer`. -/
theorem layer {I : Type} [Fintype I] (c a x : ℝ) (f : I → ℝ)
    (hx : x ≠ 0) (hm : ∀ i, |f i| ≤ |x|) (he : c*x = a*x + ∑ i, f i) :
    |c-a| ≤ (Fintype.card I:ℝ) := by
  have r : |c-a| * |x| ≤ (Fintype.card I:ℝ)*|x| := by
    rw [← abs_mul, sub_mul, he, add_sub_cancel_left]
    apply (abs_sum_le_sum_abs f univ).trans
    simpa using sum_le_sum (s := univ) (fun i _ => hm i)
  exact le_of_mul_le_mul_right r (abs_pos.mpr hx)

/-- Evaluation and quadratic approximation for a layer, `lem:projection`. -/
theorem projection {I : Type} [Fintype I] (p u w f : I → ℝ) (r y e : ℝ)
    (hu : ∑ i, p i*(u i)^2 ≤ r)
    (hw : ∑ i, p i*w i*f i ≤ e)
    (hy : ∑ i, p i*(u i+w i)*f i = y) :
    (∑ i, p i*(u i-f i)^2) ≤ r + (∑ i, p i*(f i)^2) - 2*(y-e) := by
  have mixed : ∑ i, p i*(u i+w i)*f i =
      (∑ i, p i*u i*f i) + ∑ i, p i*w i*f i := by
    simp only [mul_add, add_mul, sum_add_distrib]
  have sq (i : I) : p i*(u i-f i)^2 =
      p i*(u i)^2 + p i*(f i)^2 - 2*(p i*u i*f i) := by ring
  simp only [sq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith only [hu, hw, hy, mixed]

end FlipProfiles
