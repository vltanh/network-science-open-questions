module

public import EdgePoles.Interpolate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgePoles

variable {V : Type}

private theorem sumParts {I T : Type} [Fintype I] [Fintype T]
    (P : T → Prop) (p : T → ℂ) (q : I → T → ℂ) (v : ℂ) (z : I → ℂ) :
    (∑ t, if P t then (if P t then p t * v + ∑ i, z i * q i t else 0) else 0) =
    (∑ t, if P t then p t else 0) * v + ∑ i, z i * ∑ t, if P t then q i t else 0 := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : P t <;> simp [h]

private theorem weighted [Fintype V] (a c : V → ℂ) (b : ℂ) (v : Option V → ℂ) :
    ∑ k, weights a c b k * v k =
    (b + 1)*v none + ∑ i, ((v (some i) - v none)/(a i+1)) * c i := by
  rw [Fintype.sum_option]
  simp only [weights]
  rw [sub_mul, sum_mul, sub_eq_add_neg, add_assoc, ← sum_neg_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- Signed vertex sums realize both generators on edges. See `thm:embedding`. -/
theorem embedding {I L R : Type} [Fintype I] [Fintype L] [Fintype R]
    (G : L → R → Prop) (p : L → ℂ) (q : I → R → ℂ) (a c : I → ℂ) (b : ℂ)
    (ha : ∀ i, a i + 1 ≠ 0) (hs : Signals G p q a c b) :
    Function.Injective (lift G p q a) ∧ ∀ v,
      first G (lift G p q a v) = lift G p q a (action (weights a c b) v) ∧
      second G (lift G p q a v) = lift G p q a (diag (poles a) v) := by
  constructor
  · intro v u e
    obtain ⟨x, y, h, hp, hq⟩ := hs.root
    have h0 : v none = u none := by
      simpa [lift, put, hp, hq, h] using congrFun (congrFun e x) y
    funext k
    cases k with
    | none => exact h0
    | some i =>
      obtain ⟨l, r, hlr, hp', hq'⟩ := hs.branch i
      have hi := congrFun (congrFun e l) r
      simp [lift, put, hp', hq', hlr, h0, mul_ite] at hi
      exact sub_left_inj.mp ((div_left_inj₀ (ha i)).mp hi)
  intro v
  let z (i : I) := (v (some i) - v none) / (a i + 1)
  constructor
  · funext x y
    by_cases h : G x y
    · have hsum : (∑ r, put G (lift G p q a v) x r) =
          ((b + 1)*p x) * v none + ∑ i, z i * (c i * p x) := by
        have ht := sumParts (G x) (fun _ => p x) q (v none) z
        simpa only [lift, put, z, hs.center, hs.groups] using ht
      have hz (i : I) : (action (weights a c b) v (some i) -
          action (weights a c b) v none)/(a i+1) = -z i := by
        unfold action z
        ring
      rw [first, put, ite_eq_left h, hsum]
      simp only [put, ite_eq_left h, lift, hz]
      simp only [action, weighted, z, neg_mul, sum_neg_distrib, mul_sub, mul_add, mul_sum]
      have he : (∑ i, (v (some i) - v none)/(a i+1) * (c i * p x)) =
          ∑ i, p x * ((v (some i) - v none)/(a i+1) * c i) :=
        sum_congr rfl fun i _ => by ring
      rw [he]
      ring
    · simp [first, put, lift, h]
  · funext x y
    by_cases h : G x y
    · have hsum : (∑ l, put G (lift G p q a v) l y) =
          (∑ i, q i y) * v none + ∑ i, z i * ((a i + 1)*q i y) := by
        have ht := sumParts (fun l => G l y) p (fun i _ => q i y) (v none) z
        simpa only [lift, put, z, hs.inward, hs.leaves] using ht
      rw [second, put, ite_eq_left h, hsum]
      simp only [put, ite_eq_left h, lift, diag, poles, z, sum_mul]
      have he : (∑ i, q i y * v none) +
          (∑ i, (v (some i)-v none)/(a i+1)*((a i+1)*q i y)) =
          (∑ i, (v (some i)-v none)/(a i+1)*q i y) +
          ∑ i, (a i * v (some i) - -1 * v none)/(a i+1)*q i y := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        field_simp [ha i]
        ring
      rw [he]
      ring
    · simp [second, put, lift, h]

end EdgePoles
