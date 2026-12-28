module

public import PriceSample.Balance

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {d : ℕ} {p b c : ℝ} {x : ℕ → ℝ}

lemma Profile.error (hx : Profile c x) (d : ℕ) (p b : ℝ) (k : ℕ) :
    (k+2+c)*errorTerm d p b x k =
      ((1-p)*c*(c-d) - p*(b-c)*(k+2+c))*x (k+1) := by
  have h := (hx (k+1)).2
  push_cast at h
  unfold errorTerm
  linear_combination -(k+2+c) * (hx k).2 + (1-p)*(k+2+d) * h

private lemma above (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) (j : ℕ) :
    c < fit (sample d p x) j := by
  have hc : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have hb := Profile.bound hc hx
  have h (i : ℕ) : 0 < weight (1-p) (j+1+d) i * errorTerm d p c x (j+i) := by
    refine mul_pos (weight_pos (sub_pos.mpr hp') _ _) ?_
    apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ (j+i:ℕ)+2+c by positivity)
    rw [hx.error d p c, sub_self, mul_zero, zero_mul, sub_zero]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hp') hc) (sub_pos.mpr hd)) (hx _).1
  have t : 0 < score d p c x j :=
    positive_sum (residual d hp hp' c x hb j) (fun i => (h i).le) 0 (h 0)
  rw [score_eq hp hp' hb (hx _).1] at t
  exact sub_pos.mp (pos_of_mul_pos_right t (mul_pos hp (raw_pos hp hp' hb (hx _).1 d)).le)

private lemma slope {g : ℕ → ℝ} {a A B : ℝ} (hB : 0 < B) (s : HasSum g 0)
    (t : HasSum (fun i : ℕ => (i:ℝ) * g i) a)
    (nonpos : ∀ i : ℕ, A-B*i ≤ 0 → g i ≤ 0)
    (neg : ∀ i : ℕ, A-B*i < 0 → g i < 0)
    (pos : ∀ i : ℕ, 0 < A-B*i → 0 < g i) : 0 < A ∧ a < 0 := by
  have hA : 0 < A := by
    by_contra! h
    have z := positive_sum s.neg (fun i => neg_nonneg.mpr (nonpos i
      (sub_nonpos.mpr (h.trans (mul_nonneg hB.le (Nat.cast_nonneg i))))))
      1 (neg_pos.mpr (neg 1 (by simp only [Nat.cast_one, mul_one]; linarith)))
    simp at z
  have v : HasSum (fun i : ℕ => (A-B*i) * g i) (A*0-B*a) := by
    refine ((s.mul_left A).sub (t.mul_left B)).congr_fun fun i => ?_
    ring
  have y (i : ℕ) : 0 ≤ (A-B*i) * g i := by
    rcases le_or_gt (A-B*i) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (nonpos i h)
    · exact (mul_pos h (pos i h)).le
  have z := positive_sum v y 0 (mul_pos (by simpa using hA) (pos 0 (by simpa using hA)))
  rw [mul_zero, zero_sub, neg_pos] at z
  exact ⟨hA, neg_of_mul_neg_right z hB.le⟩

/-- The inferred shape strictly decreases to the original one with a quantitative bound. See `thm:whole`. -/
theorem whole {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) (j : ℕ) :
    c < fit (sample d p x) j ∧ fit (sample d p x) (j+1) < fit (sample d p x) j ∧
      fit (sample d p x) j ≤ c + (1-p)*c*(c-d)/(p*(j+2+c)) := by
  have hc : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have hb := Profile.bound hc hx
  have hl := above hp hp' hd hx j
  let b := fit (sample d p x) j
  let A := (1-p)*c*(c-d)-p*(b-c)*(j+2+c)
  let B := p*(b-c)
  let g (i : ℕ) := weight (1-p) (j+1+d) i * errorTerm d p b x (j+i)
  have eq (i : ℕ) : ((j+i:ℕ)+2+c)*g i =
      (A-B*i)*(weight (1-p) (j+1+d) i*x (j+i+1)) := by
    dsimp [g,A,B]
    rw [mul_left_comm, hx.error d p b]
    push_cast
    ring
  have k (i : ℕ) : 0 < weight (1-p) (j+1+d) i*x (j+i+1) :=
    mul_pos (weight_pos (sub_pos.mpr hp') _ _) (hx _).1
  have z : score d p b x j = 0 := by
    rw [score_eq hp hp' hb (hx _).1]
    exact mul_eq_zero_of_right _ (sub_self _)
  have s : HasSum g 0 := z ▸ (show HasSum g (score d p b x j) from residual d hp hp' b x hb j)
  have h := slope (A:=A) (B:=B) (mul_pos hp (sub_pos.mpr hl)) s
    (moment_first d hp hp' b x hb j)
    (fun i hi => by
      apply nonpos_of_mul_nonpos_right _ (show (0:ℝ) < (j+i:ℕ)+2+c by positivity)
      rw [eq]
      exact mul_nonpos_of_nonpos_of_nonneg hi (k i).le)
    (fun i hi => by
      apply neg_of_mul_neg_right _ (show (0:ℝ) ≤ (j+i:ℕ)+2+c by positivity)
      rw [eq]
      exact mul_neg_of_neg_of_pos hi (k i))
    (fun i hi => by
      apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ (j+i:ℕ)+2+c by positivity)
      rw [eq]
      exact mul_pos hi (k i))
  refine ⟨hl, ?_, ?_⟩
  · have h' := neg_of_mul_neg_right h.2 (mul_nonneg (sub_pos.mpr hp').le (by positivity))
    rw [score_eq hp hp' hb (hx _).1] at h'
    exact sub_neg.mp (neg_of_mul_neg_right h' (mul_pos hp (raw_pos hp hp' hb (hx _).1 d)).le)
  · change b ≤ _
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have hA := h.1
    dsimp [A] at hA
    linarith only [hA]

/-- The fitted second argument converges to the underlying parameter. See `cor:limit`. -/
theorem limitFit {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) :
    Tendsto (fit (sample d p x)) atTop (𝓝 c) := by
  have t : Tendsto (fun j : ℕ => p*(j+2+c)) atTop atTop :=
    (tendsto_atTop_add_const_right _ c (tendsto_atTop_add_const_right _ 2
      tendsto_natCast_atTop_atTop)).const_mul_atTop hp
  have z : Tendsto (fun j : ℕ => (1-p)*c*(c-d)/(p*(j+2+c))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop t
  have upper := (tendsto_const_nhds (x:=c)).add z
  rw [add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun j => (whole hp hp' hd hx j).1.le) (fun j => (whole hp hp' hd hx j).2.2)

end PriceSample
