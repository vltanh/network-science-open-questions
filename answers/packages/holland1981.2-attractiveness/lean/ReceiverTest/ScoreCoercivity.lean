module

public import ReceiverTest.ScoreCoordinates

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q : ℝ}

lemma regular.normalizer (hr : regular x b c C q) (i j : Fin n) :
    1 + x i + x j + b*x i*x j ≤ 1 + 2*C^2 + C^5 := by
  have hC : 0 < C := zero_lt_one.trans_le hr.2.1
  have hi := hr.pos i
  have hj := hr.pos j
  have hx (k) : x k ≤ C^2 := (hr.2.2.2.2.2.2 k).2.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hr.2.2.2.1 hC.le)
  have hb := hr.bpos
  calc
    _ ≤ 1 + C^2 + C^2 + C*C^2*C^2 := by gcongr <;> first | exact hx _ | exact hr.2.2.2.2.2.1
    _ = _ := by ring

lemma regular.weight_lower (hr : regular x b c C q) (e : Pair n) (s : State)
    (hs : s ≠ (true,true)) : q ≤ (C + 1/c) * (1 + 2*C^2 + C^5) * weight x b e s := by
  let a := if s.1 then (if s.2 then b*x e.val.1*x e.val.2 else x e.val.1)
    else (if s.2 then x e.val.2 else 1)
  have hc := hr.1
  have hC : 0 < C := zero_lt_one.trans_le hr.2.1
  have hx (k) : q ≤ (C + 1/c)*x k := by
    calc
      _ ≤ 1/c*x k := by
        rw [div_mul_eq_mul_div, one_mul]
        exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact (hr.2.2.2.2.2.2 k).1)
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_left (mul_nonneg hC.le (hr.pos k).le)
  have ha : q ≤ (C + 1/c)*a := by
    rcases s with ⟨_ | _,_ | _⟩
    · change q ≤ (C + 1/c)*1
      rw [mul_one]
      exact hr.2.2.2.1.trans (le_add_of_nonneg_right (by positivity))
    · exact hx _
    · exact hx _
    · exact (hs rfl).elim
  have ht := hr.weight_pos e s
  have hi := hr.pos e.val.1
  have hj := hr.pos e.val.2
  have hb := hr.bpos
  calc
    _ ≤ (C + 1/c)*a := ha
    _ = (C + 1/c) * (1 + x e.val.1 + x e.val.2 + b*x e.val.1*x e.val.2) *
        weight x b e s := by
      unfold weight dyadWeight a
      field_simp
    _ ≤ _ := by gcongr _ * ?_ * _; exact hr.normalizer _ _

private lemma pair_bound {r s t u q L : ℝ} (h : 0 < L) (hq : 0 < q) (hr : 0 < r)
    (hs : q ≤ L*s) (ht : q ≤ L*t) (hu : q ≤ L*u) (a b d f : ℝ) :
    q*((b-f)^2 + (d-f)^2) ≤ 4*L * (r*a^2 + s*b^2 + (t*d^2 + u*f^2)) := by
  have h₂ : 0 ≤ q*b^2 := by positivity
  have h₃ : 0 ≤ q*d^2 := by positivity
  have h₄ : 0 ≤ L*r*a^2 := by positivity
  linear_combination 4*b^2*hs + 4*d^2*ht + 4*f^2*hu +
    4*h₄ + 2*h₂ + 2*h₃ + mul_nonneg hq.le (sq_nonneg (b+f)) +
    mul_nonneg hq.le (sq_nonneg (d+f))

lemma pair_le (hr : regular x b c C q) (w : Effects n) (e : Pair n) :
    q * ((w.1 e.val.1 + w.2 e.val.2)^2 + (w.1 e.val.2 + w.2 e.val.1)^2) ≤
      K c C * ∑ s, weight x b e s * (value x b w e s)^2 := by
  have hc := hr.1
  have hC : 0 < C := zero_lt_one.trans_le hr.2.1
  have hc' : 0 < (C + 1/c) * (1 + 2*C^2 + C^5) := by positivity
  have h := pair_bound hc' hr.2.2.1 (hr.weight_pos e (true,true))
    (hr.weight_lower e (true,false) (by decide)) (hr.weight_lower e (false,true) (by decide))
    (hr.weight_lower e (false,false) (by decide))
    (value x b w e (true,true)) (value x b w e (true,false))
    (value x b w e (false,true)) (value x b w e (false,false))
  have ha : value x b w e (true,false) - value x b w e (false,false) =
      w.1 e.val.1 + w.2 e.val.2 := by
    simp only [value, Bool.false_eq_true, ↓reduceIte]
    ring
  have hb : value x b w e (false,true) - value x b w e (false,false) =
      w.1 e.val.2 + w.2 e.val.1 := by
    simp only [value, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [ha,hb, ← mul_assoc 4] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  exact h

lemma off_le (hr : regular x b c C q) (w : Effects n) :
    q * off (fun i j => (w.1 i + w.2 j)^2) ≤ K c C * ‖design x b w‖^2 := by
  rw [norm_design_sum hr, ← pair_sum, mul_sum, mul_sum]
  exact sum_le_sum fun e _ => pair_le hr w e

lemma energy_split (u v : Fin n → ℝ) :
    energy u v = off (fun i j => (u i + v j)^2) + totalSq (fun i => u i + v i) := by
  unfold energy off totalSq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (u i + v i)^2 = ∑ j, if i = j then (u i + v j)^2 else 0 := by simp
  rw [h, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

lemma centered_le (hr : regular x b c C q) (hn : 4 ≤ n) (w : Effects n)
    (hv : ∑ i, w.2 i = 0) :
    n*q*(totalSq w.1 + totalSq w.2) ≤ 2*K c C * ‖design x b w‖^2 := by
  have hh := energy_split w.1 w.2
  rw [full _ _ hv, Fintype.card_fin] at hh
  have hh' : (n:ℝ) * (totalSq w.1 + totalSq w.2) ≤
      2 * off (fun i j => (w.1 i + w.2 j)^2) := by
    have hs : 0 ≤ totalSq w.1 + totalSq w.2 :=
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hh, loops w.1 w.2, mul_le_mul_of_nonneg_right hn' hs]
  linarith only [mul_le_mul_of_nonneg_left hh' hr.2.2.1.le, off_le hr w]

lemma center_effects (hn : 4 ≤ n) (w : Effects n) :
    ∃ v : Effects n, (∑ i, v.2 i = 0) ∧
      (∀ i j, v.1 i + v.2 j = w.1 i + w.2 j) ∧ design x b v = design x b w := by
  let a := (∑ i, w.2 i) / n
  let v : Effects n := (fun i => w.1 i + a, fun j => w.2 j - a)
  have he (i j) : v.1 i + v.2 j = w.1 i + w.2 j := by dsimp [v]; ring
  refine ⟨v,?_,he,?_⟩
  · have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp only [v, a, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne', sub_self]
  · ext z
    change Real.sqrt (weight x b z.1 z.2) * value x b v z.1 z.2 =
      Real.sqrt (weight x b z.1 z.2) * value x b w z.1 z.2
    simp only [value, he]

lemma entry_le (hr : regular x b c C q) (hn : 4 ≤ n) (w : Effects n) (i j : Fin n) :
    n*q*(w.1 i + w.2 j)^2 ≤ 4*K c C * ‖design x b w‖^2 := by
  obtain ⟨v,hv,he,hd⟩ := center_effects (x := x) (b := b) hn w
  have hl (a : Fin n → ℝ) (k : Fin n) : (a k)^2 ≤ totalSq a :=
    single_le_sum (f := fun i => (a i)^2) (fun _ _ => sq_nonneg _) (mem_univ k)
  have ha : (v.1 i + v.2 j)^2 ≤ 2*(totalSq v.1 + totalSq v.2) := by
    nlinarith only [sq_nonneg (v.1 i-v.2 j), hl v.1 i, hl v.2 j]
  rw [← he, ← hd]
  have hq : 0 ≤ (n:ℝ)*q := mul_nonneg (Nat.cast_nonneg _) hr.2.2.1.le
  linarith only [mul_le_mul_of_nonneg_left ha hq, centered_le hr hn v hv]

lemma regular.arc_prob (hr : regular x b c C q) (i j : Fin n) :
    0 ≤ arcProb (x i) (x j) b ∧ arcProb (x i) (x j) b ≤ 1 := by
  have hi := hr.pos i
  have hj := hr.pos j
  have hb := hr.bpos
  unfold arcProb
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hj]

lemma value_le (hr : regular x b c C q) (hn : 4 ≤ n) (w : Effects n)
    (e : Pair n) (s : State) :
    n*q*(value x b w e s)^2 ≤ 16*K c C * ‖design x b w‖^2 := by
  have ha (i j : Fin n) (u : Bool) :
      (((if u then 1 else 0) - arcProb (x i) (x j) b) * (w.1 i + w.2 j))^2 ≤
        (w.1 i + w.2 j)^2 := by
    obtain ⟨hl,hu⟩ := hr.arc_prob i j
    rw [mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    split_ifs <;> nlinarith
  have h (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h' : (value x b w e s)^2 ≤
      2*((w.1 e.val.1 + w.2 e.val.2)^2 + (w.1 e.val.2 + w.2 e.val.1)^2) := by
    dsimp [value]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (ha _ _ _) (ha _ _ _))
      (by norm_num))
  have hq : 0 ≤ (n:ℝ)*q := mul_nonneg (Nat.cast_nonneg _) hr.2.2.1.le
  linarith only [mul_le_mul_of_nonneg_left h' hq,
    entry_le hr hn w e.val.1 e.val.2, entry_le hr hn w e.val.2 e.val.1]

end Score
end ReceiverTest
