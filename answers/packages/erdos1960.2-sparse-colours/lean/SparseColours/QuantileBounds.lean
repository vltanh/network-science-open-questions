module

public import SparseColours.Crossing

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {a b : ℝ} {m n : ℕ} {q r : ℕ} [NeZero q]

lemma crossing_cdf (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (hb : b ≤ 1) : b ≤ failureProb V q r (crossingQuantile V q r b) := by
  let I := {k : ℕ | b ≤ failureProb V q r k}
  have hI : I.Nonempty := by
    refine ⟨lengthAll V+1,?_⟩
    change b ≤ failureProb V q r _
    have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
    have h (ω : Fresh V (lengthAll V)) :
        total (feasible q r) 0 ω.val ≤ ((lengthAll V+1:ℕ):ℝ) := by
      rw [Nat.cast_succ]
      exact (length_le (feasible_anti q r) _ _).trans (mul_le_of_le_one_right
        (by positivity) (by unfold feasible; split <;> norm_num))
    unfold failureProb
    simp only [ite_eq_left (h _),avg_const]
    exact hb
  exact Nat.sInf_mem hI

lemma first_crossing (h : a ≤ failureProb V q r m) : crossingQuantile V q r a ≤ m :=
  Nat.sInf_le (s:={k | a ≤ failureProb V q r k}) h

lemma before_crossing (h : m < crossingQuantile V q r a) : failureProb V q r m < a :=
  lt_of_not_ge fun hh => h.not_ge (first_crossing hh)

lemma crossing_pos (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1) : 0 < crossingQuantile V q r a := by
  have h := crossing_cdf V q r ha1
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,empty_good] at h
  exact ha.not_ge h

lemma crossing_order (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (hab : a ≤ b) (hb : b ≤ 1) : crossingQuantile V q r a ≤ crossingQuantile V q r b :=
  first_crossing (hab.trans (crossing_cdf V q r hb))

lemma total_nat (q : ℕ) [NeZero q] (r : ℕ) (x : Graph V) (ω : Fin m → Pair V) :
    ∃ k : ℕ, total (feasible q r) x ω = (k:ℝ) := by
  induction m generalizing x with
  | zero =>
    simp only [total,history]
    unfold feasible
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih (ω 0 ::ₘ x) (Fin.tail ω)
    rw [total_succ,hk,feasible]
    split
    · exact ⟨k+1,by rw [Nat.cast_succ,add_comm]⟩
    · exact ⟨k,by simp⟩

lemma pair_variance {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    avg (fun x => avg fun y => (f x - f y)^2) = 2 * variance f := by
  simp only [avg_add,avg_const,sub_sq,avg_sub,avg_mul,mul_avg,variance]
  ring

lemma variance_gap (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (hmn : m ≤ n) (hn : 0 < n) :
    (failureProb V q r m * (1 - failureProb V q r (n-1))) * ((n:ℝ)-m)^2 ≤
      2 * variance (fun ω : Fresh V (lengthAll V) => total (feasible q r) 0 ω.val) := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  let f (ω : Fresh V (lengthAll V)) := total (feasible q r) 0 ω.val
  let g (t : ℕ) (ω : Fresh V (lengthAll V)) : ℝ := if f ω ≤ t then 1 else 0
  have h (x y : Fresh V (lengthAll V)) :
      (g m x * (1 - g (n-1) y)) * ((n:ℝ)-m)^2 ≤ (f x - f y)^2 := by
    unfold g
    split_ifs with hx hy
    · simpa using sq_nonneg (f x - f y)
    · obtain ⟨k,hk⟩ := total_nat q r 0 y.val
      change f y = _ at hk
      rw [hk] at hy
      have hn' : n-1 < k := by exact_mod_cast lt_of_not_ge hy
      have h₁ : (n:ℝ) ≤ f y := by rw [hk]; exact_mod_cast (show n ≤ k by omega)
      rw [sub_zero,mul_one,one_mul,← neg_sq (f x - f y)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hmn)) (by linarith) _
    · simpa using sq_nonneg (f x - f y)
    · simpa using sq_nonneg (f x - f y)
  have hh := avg_le (fun x => avg_le (h x))
  rw [pair_variance] at hh
  simp only [avg_mul,mul_avg,avg_sub,avg_const] at hh
  exact hh


lemma variance_quantiles (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (a * (1-b)) * ((crossingQuantile V q r b:ℝ) - crossingQuantile V q r a)^2 ≤
      2 * variance (fun ω : Fresh V (lengthAll V) => total (feasible q r) 0 ω.val) := by
  have h₀ := crossing_pos V q r (ha.trans hab) hb.le
  have h₁ := crossing_cdf V q r (hab.trans hb).le
  have h₂ := before_crossing (V:=V) (q:=q) (r:=r)
    (show crossingQuantile V q r b-1 < crossingQuantile V q r b by omega)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (sub_le_sub_left h₂.le _)
    (sub_nonneg.mpr hb.le) (ha.le.trans h₁)) (sq_nonneg _)).trans
      (variance_gap V q r (crossing_order V q r hab.le hb.le) h₀)

lemma upper_width (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      (crossingQuantile V q r b:ℝ) - crossingQuantile V q r a ≤
        C * Real.sqrt (Fintype.card V) := by
  obtain ⟨D,hD,h⟩ := simple_variance q hq R
  have hp := mul_pos ha (sub_pos.mpr hb)
  refine ⟨Real.sqrt (2*D/(a*(1-b))),by positivity,?_⟩
  intro V _ hn r hr
  have hh := (variance_quantiles V q r ha hab hb).trans
    (mul_le_mul_of_nonneg_left (h hn r hr) (by norm_num : (0:ℝ) ≤ 2))
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [hh]

lemma early (q : ℕ) [NeZero q] (R : ℕ) (hb : b < 1) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V], N ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      crossingQuantile V q r b ≤ horizon q R * Fintype.card V ∧
      horizon q R * Fintype.card V ≤ lengthAll V := by
  let Γ := horizon q R
  have h₁ := sub_pos.mpr hb
  obtain ⟨N,hN⟩ := exists_nat_ge (penalty Γ / (1-b))
  refine ⟨N+2*q+2*Γ+4,?_⟩
  intro V _ hn r hr
  have hn' : (2:ℝ)*Γ + 1 ≤ Fintype.card V :=
    by exact_mod_cast (show 2*Γ+1 ≤ Fintype.card V by omega)
  have hh : Γ * Fintype.card V ≤ lengthAll V := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [lengthAll,Nat.cast_choose_two,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (Fintype.card V))]
  refine ⟨first_crossing ?_,hh⟩
  rw [failure_formula q r hh]
  have hf := fresh_avg (show 2 ≤ Fintype.card V by omega) le_rfl hh
    (f:=fun ω => feasible q r (lastGraph 0 ω)) (fun _ => feasible_nonneg _ _ _)
  rw [last_avg] at hf
  have hp : 0 < penalty Γ := Real.exp_pos _
  apply le_sub_comm.mp
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (improbable q (by omega) hr) hp.le).trans ?_)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he : penalty Γ / (1-b) ≤ Real.exp (Fintype.card V:ℝ) := by
    refine hN.trans (le_trans ?_ (Real.add_one_le_exp _))
    have hv : (N:ℝ) ≤ Fintype.card V := by exact_mod_cast (show N ≤ Fintype.card V by omega)
    linarith
  rw [mul_comm]
  exact (div_le_iff₀ h₁).mp he


lemma accumulate {P : ℕ → ℝ} {d : ℝ} (h : m ≤ n)
    (hs : ∀ l, l < n → P (l+1) - P l ≤ d) :
    P n - P m ≤ ((n:ℝ)-m)*d := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [Nat.cast_succ]
    linarith only [ih (fun l hl => hs l (by omega)),hs k (by omega)]

lemma lower_width (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {V : Type} [Fintype V], N ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤
        (crossingQuantile V q r b:ℝ) - crossingQuantile V q r a := by
  let Γ := horizon q R
  obtain ⟨D,hD,h⟩ := simple_atom Γ
  obtain ⟨K,hK⟩ := early q R hb
  have h₀ := sub_pos.mpr hab
  obtain ⟨N,hN⟩ := exists_nat_ge ((2*D/(b-a))^2)
  refine ⟨(b-a)/(2*D),N+K+4,by positivity,?_⟩
  intro V _ hn r hr
  have hn' : 4 ≤ Fintype.card V := by omega
  have hh := hK (show K ≤ Fintype.card V by omega) r hr
  let l := crossingQuantile V q r a
  let k := crossingQuantile V q r b
  have hl : 0 < l := crossing_pos V q r ha (hab.trans hb).le
  have h₁ : l ≤ k := crossing_order V q r hab.le hb.le
  have h₂ := accumulate (P:=failureProb V q r) (show l-1 ≤ k by omega)
    (fun i hi => h hn' q hq r i (hi.le.trans hh.1) (hi.trans_le (hh.1.trans hh.2)))
  have h₃ := before_crossing (V:=V) (q:=q) (r:=r)
    (show l-1 < crossingQuantile V q r a from Nat.sub_lt hl (by decide))
  have h₄ := (sub_le_sub (crossing_cdf V q r hb.le) h₃.le).trans h₂
  have hp := Real.sqrt_pos.mpr (cast_pos (V:=V) (by omega))
  rw [Nat.cast_sub hl,Nat.cast_one,← mul_div_assoc,le_div_iff₀ hp] at h₄
  have h₅ : 2*D/(b-a) ≤ Real.sqrt (Fintype.card V) :=
    Real.le_sqrt_of_sq_le (hN.trans (by exact_mod_cast (show N ≤ Fintype.card V by omega)))
  rw [div_le_iff₀ h₀] at h₅
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change (b-a) * Real.sqrt (Fintype.card V) ≤ ((k:ℝ)-l) * (2*D)
  linarith only [h₄,h₅]

theorem sharp_window (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤
          (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ∧
      (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ≤
          C * Real.sqrt (Fintype.card V) := by
  obtain ⟨C,hC,hu⟩ := upper_width q hq R ha hab hb
  obtain ⟨c,N,hc,hl⟩ := lower_width q hq R ha hab hb
  exact ⟨c,C,N+2,hc,hC,fun {_} _ hn r hr => ⟨hl (by omega) r hr,hu (by omega) r hr⟩⟩

theorem linear_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * (Fintype.card V : ℝ) ≤
        variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
          total (feasible q r) 0 ω.val) := by
  obtain ⟨c,N,hc,h⟩ := lower_width q hq R (a:=1/4) (b:=3/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c^2/32,N,by positivity,?_⟩
  intro V _ hn r hr
  have hv := variance_quantiles V q r (a:=1/4) (b:=3/4)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := pow_le_pow_left₀ (by positivity) (h hn r hr) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h₂
  linarith only [hv,h₂]

end SparseColours.Occ
