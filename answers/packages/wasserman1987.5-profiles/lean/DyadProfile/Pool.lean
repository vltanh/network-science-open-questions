module

public import DyadProfile.Defs

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace DyadProfile


private theorem point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    (√a - √b)^2 ≤ a * (log a - log b) + b - a := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp [Real.sq_sqrt hb]
  have h0 := hs h
  have h1 := Real.sqrt_pos_of_pos h
  have h2 := Real.sqrt_pos_of_pos h0
  have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne', Real.log_sqrt hb, Real.log_sqrt ha] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 ha
  rw [mul_sub a, mul_sub a, show a * (√b / √a) = √a * √b by
    rw [← mul_div_assoc]
    rw [div_eq_iff h1.ne', mul_right_comm √a, Real.mul_self_sqrt ha]] at h4
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Finite divergence controls the squared root distance, including zeros. See `lem:kl`. -/
theorem divergence {S : Type} [Fintype S] (p q : S → ℝ)
    (hp : Law p) (hq : Law q) (hs : Covers p q) :
    gap p q ≤ kl p q := by
  have ht := sum_le_sum (s := univ) fun a _ => point _ _ (hp.1 a) (hq.1 a) (hs a)
  rwa [sum_sub_distrib, sum_add_distrib, hp.2, hq.2, add_sub_cancel_right] at ht

/-- Decompose profile loss at a weighted cell partition. See `thm:pool`. -/
theorem pooling {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (w : I → ℝ) (p : I → S → ℝ) (c : I → J) (r q : J → S → ℝ)
    (hr : ∀ j a, ∑ i with c i = j, w i * p i a =
      ∑ i with c i = j, w i * r j a) :
    loss w p (q ∘ c) = loss w p (r ∘ c) + loss w (r ∘ c) (q ∘ c) := by
  have hcross (a : S) (u : J → ℝ) :
      ∑ i, w i * p i a * u (c i) = ∑ i, w i * r (c i) a * u (c i) := by
    rw [← sum_fiberwise univ c, ← sum_fiberwise univ c (fun i => w i * r (c i) a * u (c i))]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = (∑ i with c i = j, w i * p i a) * u j := by
        rw [sum_mul]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by
        rw [hr j a, sum_mul]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  unfold loss kl
  simp only [Function.comp_apply, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f :=
    fun i a => w i * p i a * (log (p i a) - log (r (c i) a))),
    sum_comm (s := univ) (t := univ) (f :=
    fun i a => w i * r (c i) a * (log (r (c i) a) - log (q (c i) a))),
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := hcross a (fun j => log (r j a) - log (q j a))
  rw [← h, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Pooled frequencies maximize likelihood with a quantitative gap. See `thm:optimal`. -/
theorem optimal {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (w : I → ℝ) (p : I → S → ℝ) (c : I → J) (r q : J → S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ j a, ∑ i with c i = j, w i * p i a =
      ∑ i with c i = j, w i * r j a)
    (hl : ∀ j, Law (r j)) (hq : ∀ j, Law (q j)) (hs : ∀ j, Covers (r j) (q j)) :
    loss w p (r ∘ c) + ∑ i, w i * gap (r (c i)) (q (c i)) ≤ loss w p (q ∘ c) := by
  rw [pooling w p c r q hr]
  exact add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (divergence _ _ (hl (c i)) (hq (c i)) (hs (c i))) (hw i))

end DyadProfile
