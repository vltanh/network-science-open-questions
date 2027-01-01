module

public import Broom.Comparisons

@[expose] public section
open Finset
noncomputable section

namespace Broom

private def envelope (m : ℕ) (t : ℝ) :=
  (3+t)*(1+t)^(m+2)/(4*(1-t)) - 4 * 2^m*t^2

private lemma cubic (t : ℝ) (ht : t ≤ 1/4) :
    15/64 ≤ 7-64*t+279*t^2-525*t^3 := by
  let u := 1/4-t
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have q : 0 ≤ 525*u^2 - 459/4*u + 367/16 := by
    nlinarith [sq_nonneg (4200*u - 459)]
  have h := mul_nonneg hu q
  dsimp [u] at h
  linarith

private lemma baseEnvelope {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    envelope 3 t < 4/3 := by
  have p : 0 < 1-t := by linarith
  have d : 0 ≤ 21 - 75*t - 24*t^2 - 3*t^3 := by
    linarith [pow_le_pow_left₀ ht.le hu 2, pow_le_pow_left₀ ht.le hu 3]
  have a := mul_nonneg (pow_nonneg ht.le 3) d
  rw [envelope, show (3:ℕ)+2 = 5 by rfl]
  field_simp
  linarith [cubic t hu]

private lemma envelopeStep {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) (m : ℕ)
    (h : envelope m t ≤ envelope (m+1) t) :
    t ≤ (3+t)*(1+t)^2/(16*(1-t)) * ((1+t)/2)^m := by
  have p : 0 < 1-t := by linarith
  unfold envelope at h
  rw [pow_succ (2:ℝ) m, pow_add (1+t) (m+1) 2, pow_succ (1+t) m,
    pow_add (1+t) m 2] at h
  rw [div_pow]
  field_simp at h ⊢
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith

private lemma stepEstimate {t u : ℝ} {m : ℕ} (ht : 0 < t) (hu : t ≤ u)
    (hu' : u < 1) (h : t ≤ (3+t)*(1+t)^2/(16*(1-t)) * ((1+t)/2)^m) :
    t ≤ (3+u)*(1+u)^2/(16*(1-u)) * ((1+u)/2)^m := by
  have pos : 0 < u := ht.trans_le hu
  have b : 0 < 1-u := sub_pos.mpr hu'
  apply h.trans
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (by positivity) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _

private lemma compactBound (m : ℕ) (hm : 3 ≤ m) :
    (m+3 : ℝ) * (175/648 * (5/9)^m) < 1/3 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h : (3 : ℝ) ≤ i := by exact_mod_cast hi
    rw [Nat.cast_succ, pow_succ]
    have b : 0 ≤ (5/9 : ℝ)^i := by positivity
    linarith [mul_le_mul_of_nonneg_right h b]

private lemma geometric (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (1-n*t)*(1+t)^n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have d : 0 ≤ (n+1:ℝ)*t^2*(1+t)^n := by positivity
    linarith

private lemma envelopeBound {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4)
    (m : ℕ) (hm : 3 ≤ m) : envelope m t < 4/3 := by
  induction m, hm using Nat.le_induction with
  | base => exact baseEnvelope ht hu
  | succ i hi ih =>
    rcases lt_or_ge (envelope (i+1) t) (envelope i t) with e|e
    · exact e.trans ih
    have h := envelopeStep ht hu i e
    have first := stepEstimate ht hu (by norm_num) h
    norm_num at first
    have t9 : t ≤ 1/9 := by
      linarith [pow_le_pow_of_le_one (show (0:ℝ) ≤ 5/8 by norm_num) (by norm_num) hi]
    have second := stepEstimate ht t9 (by norm_num) h
    norm_num at second
    have compact : (i+3:ℝ)*t < 1/3 :=
      (mul_le_mul_of_nonneg_left second (by positivity : (0:ℝ) ≤ i+3)).trans_lt
        (compactBound i hi)
    have geom := geometric t ht (i+3)
    push_cast at geom
    have pow : (1+t)^(i+3) < 3/2 := by
      nlinarith [mul_lt_mul_of_pos_right compact (by positivity : 0 < (1+t)^(i+3))]
    have p : 0 < 1-t := by linarith
    have c : (3+t)/(4*(1-t)) ≤ 7/8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have k := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (1+t)^(i+3))
    rw [envelope, mul_div_right_comm]
    have z : 0 ≤ 4 * (2:ℝ)^(i+1)*t^2 := by positivity
    linarith


private lemma endpointFraction {y : ℝ} (p : 0 < y) (u : y ≤ 1/8) :
    4/3*y < 4-(1+5/2 + ((1/2)*(1-y)/((1-1/2)*(1+y*(1/2))) -
      (1/2)*(1-y^2)/(1-y^2*(1/2)^2))) := by
  have a : 0 < (2:ℝ)^2-y^2 := by nlinarith
  have b : 0 < 1+y*(1/2) := by positivity
  have h : 0 < (4-27*y+8*y^2)*y*(2+y) := by
    have t : 0 < 4-27*y+8*y^2 := by nlinarith
    positivity
  field_simp
  linarith

private lemma endpointGap (m : ℕ) (hm : 3 ≤ m) :
    4/3 < 2^m * (4 - pathCost m (5/2)) := by
  have p : 0 < (1/2:ℝ)^m := by positivity
  have u : (1/2:ℝ)^m ≤ 1/8 := by
    convert pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) hm using 1
    norm_num
  have b := endpointFraction p u
  obtain ⟨r,h⟩ := pathClosed (1/2) (by norm_num) (by norm_num) m
  rw [show (1/2:ℝ)+1/(1/2) = 5/2 by norm_num, pow_add, Nat.mul_comm 2, pow_mul] at r
  rw [show (1/2:ℝ)+1/(1/2) = 5/2 by norm_num, pow_succ] at h
  rw [pathCost, pathDeep, r, h]
  have id : (2:ℝ)^m * (4/3 * (1/2)^m) = 4/3 := by
    rw [one_div_pow]
    field_simp
  exact id.symm.trans_lt (mul_lt_mul_of_pos_left b (by positivity))

private lemma rayTail {q : ℝ} (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    q^2/(1-q) - pathDeep (q+1/q) j ≤ (1+q)*q^(j+1)/(1-q) := by
  have p := sub_pos.mpr hu
  have h : q/(1-q) - pathMass (q+1/q) j =
      (1+q)*q^(j+1)/((1-q)*(1+q^(j+1))) := by
    rw [(pathClosed q hq hu j).2]
    field_simp
    ring
  have b : (1+q)*q^(j+1)/((1-q)*(1+q^(j+1))) ≤ (1+q)*q^(j+1)/(1-q) := by
    apply div_le_div₀ (by positivity) le_rfl p
    exact le_mul_of_one_le_right p.le (by linarith [pow_pos hq (j+1)])
  have id : q^2/(1-q) = q/(1-q)-q := by field_simp; ring
  rw [pathDeep, id]
  linarith [ratioBelowRay hq hu j]

private lemma rayEnvelope {q : ℝ} (hq : 0 < q) (hu : q < 1) (m : ℕ) :
    2^m * (4 - pathCost (m+1) (q+1/q)) ≤ envelope m (2*q-1) := by
  have p := sub_pos.mpr hu
  have d : 4*(2*q-1)^2 ≤ (2*q-1)^2/(q*(1-q)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (sq_nonneg (2*q-1)) (sq_nonneg (2*q-1))]
  have e : 4 - pathCost (m+1) (q+1/q) ≤
      (1+q)*q^(m+2)/(1-q) - 4*(2*q-1)^2 := by
    rw [pathCost]
    linarith [limitCost q hq hu, rayTail hq hu (m+1)]
  refine (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 2^m)).trans_eq ?_
  rw [envelope, show 1+(2*q-1)=2*q by ring,
    show 1-(2*q-1)=2*(1-q) by ring, mul_pow, pow_add (2:ℝ) m 2]
  field_simp
  ring

private lemma costStep {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    pathCost m x < pathCost (m+1) x := by
  cases m with
  | zero => omega
  | succ m =>
    rw [pathCost, pathCost, deepSucc, deepSucc]
    apply add_lt_add_right
    have p : 0 < pathRatio x (m+1) := by
      rw [pathRatio]
      exact one_div_pos.mpr (ratioDenom hx _)
    have v := massStrict hx (Nat.lt_succ_self m)
    exact mul_lt_mul_of_pos (ratioStrict hx (Nat.lt_succ_self _)) v p
      ((massNonneg hx m).trans_lt v)

/-- Uniform comparison between consecutive path lengths, from length three. See `lem:exclude`. -/
theorem uniformComparison (m : ℕ) (hm : 3 ≤ m) (x : ℝ) (hx : Real.sqrt 5 ≤ x) :
    pathCost m (5/2) < pathCost (m+1) x := by
  rcases lt_or_ge x (5/2) with h|h
  · obtain ⟨q,hq,hu,rfl⟩ := rayParameter (cutoff.trans_le hx)
    have lo : 1/2 < q := by
      by_contra! k
      have z := rayOrder hq k (by norm_num)
      rw [show (1/2:ℝ)+1/(1/2) = 5/2 by norm_num] at z
      linarith
    have up : q ≤ 5/8 := by
      by_contra! k
      have z := rayOrder (show (0:ℝ) < 5/8 by norm_num) k.le hu
      have s : 5/8 + 1/(5/8) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have b := (rayEnvelope hq hu m).trans_lt
      (envelopeBound (by linarith) (by linarith) m hm)
    have k := b.trans (endpointGap m hm)
    exact lt_of_mul_lt_mul_left (by linarith :
      2^m * pathCost m (5/2) < 2^m * pathCost (m+1) (q+1/q)) (by positivity)
  · exact (costStep (by norm_num : (2:ℝ) ≤ 5/2) (by omega : 1 ≤ m)).trans_le
      ((endpointIncreasing (by omega : 2 ≤ m+1)).monotoneOn le_rfl h h)

/-- The low-degree bound above the cutoff. See `lem:exclude`. -/
theorem lowDegree (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hd : d ≤ 5) (hx : Real.sqrt 5 ≤ x) :
    (n ≤ 8 → 1 + Real.sqrt ((n:ℝ)-1) < S) ∧
    (9 ≤ n → pathCost (n-6) (5/2) < S) := by
  refine ⟨shortBound R h hd hx, ?_⟩
  intro hn
  exact (uniformComparison (n-6) (by omega) x hx).trans_le
    (R.lengthBound hx (by omega))

end Broom
