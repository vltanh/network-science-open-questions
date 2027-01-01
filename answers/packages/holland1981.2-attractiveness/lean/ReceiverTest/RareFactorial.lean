module

public import ReceiverTest.MutualMean
public import ReceiverTest.PoissonTotal
public import ReceiverTest.IsolateMargins

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

lemma falling_sum {d : ℝ} (hd : 0 < d) (r : ℕ) :
    HasSum (fun k : ℕ => prob d k * (k.descFactorial r:ℝ)) (d^r) := by
  induction r with
  | zero => simpa using (poissonMean _ hd).1
  | succ r ih =>
    rw [← hasSum_nat_add_iff' 1,pow_succ']
    simp only [sum_range_one,Nat.zero_descFactorial_succ,Nat.cast_zero,mul_zero,sub_zero,
      Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,prob_step]
    simpa only [← mul_assoc] using (ih.mul_left d)

lemma second_falling (k : ℕ) :
    (k.descFactorial 2:ℝ) = (k:ℝ)*(k-1) := by
  cases k <;> simp [Nat.descFactorial,mul_comm]

lemma poisson_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {d : ℝ} (hd : 0 < d)
    (hl : HasLaw X (poissonMeasure d.toNNReal) P)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) {m : ℝ} (hs : HasSum (fun k => prob d k * f k) m) :
    Integrable (fun ω => f (X ω)) P ∧ (∫ ω, f (X ω) ∂P) = m := by
  have hi : Integrable f (poissonMeasure d.toNNReal) := by
    rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hd.le]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hf _)]
    exact hs.summable
  refine ⟨hl.integrable_comp hi,(hl.integral_comp hi.aestronglyMeasurable).trans ?_⟩
  rw [integral_poissonMeasure,Real.coe_toNNReal _ hd.le]
  simp only [smul_eq_mul]
  exact hs.tsum_eq

lemma falling_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {d : ℝ} (hd : 0 < d)
    (hl : HasLaw X (poissonMeasure d.toNNReal) P) (r : ℕ) :
    Integrable (fun ω => ((X ω).descFactorial r:ℝ)) P ∧
      (∫ ω, ((X ω).descFactorial r:ℝ) ∂P) = d^r :=
  poisson_moment hd hl _ (fun _ => Nat.cast_nonneg _) (falling_sum hd r)

lemma centered_second {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {d : ℝ} (hd : 0 < d)
    (hl : HasLaw X (poissonMeasure d.toNNReal) P) :
    Integrable (fun ω => ((X ω:ℝ)-d)^2) P ∧ (∫ ω, ((X ω:ℝ)-d)^2 ∂P) = d :=
  poisson_moment hd hl _ (fun _ => sq_nonneg _) (central_moments d hd).1

open Matching

variable {n : ℕ}

def touch (i : Fin n) := univ.filter fun p : Sites n => i = p.1 ∨ i = p.2

def degreeCount (Y : Sites n → ℕ) (i : Fin n) := ∑ p ∈ touch i, Y p

def pairs (Y : Sites n → ℕ) : ℝ := ∑ i, ((degreeCount Y i).descFactorial 2:ℝ)

def intensity (x : Fin n → ℝ) (i : Fin n) := ∑ p ∈ touch i, x p.1

lemma degree_law {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (i : Fin n) :
    HasLaw (fun Y => degreeCount Y i)
      (poissonMeasure (intensity x i).toNNReal) (matrixLaw x) := by
  let r := fun p : Sites n => (x p.1).toNNReal
  let X := fun p (Y : Sites n → ℕ) => Y p
  have hm (p) : Measurable (X p) := measurable_pi_apply _
  have hi : iIndepFun X (matrixLaw x) :=
    iIndepFun_pi (μ := fun p => poissonMeasure (r p))
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs (s : Finset (Sites n)) : HasLaw (∑ p ∈ s, X p)
      (poissonMeasure (∑ p ∈ s, r p)) (matrixLaw x) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : poissonMeasure 0 = Measure.dirac 0 := by
        apply Measure.ext_of_singleton
        intro k
        cases k <;> simp [poissonMeasure_singleton]
      rw [sum_empty,sum_empty,he]
      exact hasLaw_dirac_iff.mpr (Eventually.of_forall fun _ => rfl)
    | @insert p s hp ih =>
      have he : HasLaw (X p) (poissonMeasure (r p)) (matrixLaw x) :=
        (measurePreserving_eval (fun j => poissonMeasure (r j)) p).hasLaw
      rw [sum_insert hp,sum_insert hp,add_comm,add_comm (r p)]
      exact (hi.indepFun_finsetSum_of_notMem hm hp).hasLaw_add_poissonMeasure ih he
  have hsum : (intensity x i).toNNReal = ∑ p ∈ touch i, r p := by
    ext
    simp only [intensity,r,NNReal.coe_sum,Real.coe_toNNReal _ (hx _).le,
      Real.coe_toNNReal _ (sum_nonneg (s := touch i) fun p _ => (hx p.1).le)]
  rw [hsum,show (fun Y => degreeCount Y i) = ∑ p ∈ touch i, X p by
    funext y; simp only [degreeCount,Finset.sum_apply,X]]
  exact hs (touch i)

lemma intensity_bounds {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (i : Fin n) :
    0 < intensity x i ∧ intensity x i ≤ n*x i + ∑ j, x j := by
  refine ⟨sum_pos (fun p _ => hx p.1) ⟨(i,i),by simp [touch]⟩,?_⟩
  unfold intensity touch
  rw [sum_filter,Fintype.sum_prod_type]
  have h (j k : Fin n) : (if i = j ∨ i = k then x j else 0) ≤
      (if i = j then x j else 0) + (if i = k then x j else 0) := by
    split_ifs with h₁ h₂ h₃ <;> first | linarith [hx j] | tauto
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => h j k).trans ?_
  simp [sum_add_distrib]

lemma pairs_nonneg (Y : Sites n → ℕ) : 0 ≤ pairs Y :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma pairs_zero (Y : Sites n → ℕ) (h : pairs Y < 1) : pairs Y = 0 := by
  unfold pairs at *
  rw [← Nat.cast_sum] at *
  have hh : (∑ i, (degreeCount Y i).descFactorial 2) < 1 := by exact_mod_cast h
  rw [Nat.lt_one_iff.mp hh,Nat.cast_zero]

lemma pairs_moment (P : Measure (CellRow n)) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hl : P.map Prod.snd = matrixLaw x)
    {B : ℝ} (hb : ∀ i, n*x i + (∑ j, x j) ≤ B) :
    Integrable (fun ω => pairs ω.2) P ∧
    (∫ ω, pairs ω.2 ∂P) ≤ n * B^2 := by
  have hlaw : HasLaw Prod.snd (matrixLaw x) P := ⟨measurable_snd.aemeasurable,hl⟩
  have h (i) := falling_moment (intensity_bounds hx i).1 ((degree_law hx i).comp hlaw) 2
  simp only [Function.comp_apply] at h
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  unfold pairs
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  refine (sum_le_sum (g := fun _ => B^2) fun i _ => (h i).2.trans_le ?_).trans ?_
  · exact pow_le_pow_left₀ (intensity_bounds hx i).1.le
      ((intensity_bounds hx i).2.trans (hb i)) 2
  · simp

lemma abs_nat_gap {u v : ℕ} (h : |(u:ℝ)-v| < 1) : u = v := by
  have h₁ : (u:ℝ) < v+1 := by linarith [(abs_lt.mp h).2]
  have h₂ : (v:ℝ) < u+1 := by linarith [(abs_lt.mp h).1]
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₁))
    (Nat.lt_succ_iff.mp (by exact_mod_cast h₂))

lemma cell_equal {ω : CellRow n} (h : cellError ω < 1) (i j : Fin n) :
    (ω.2 (i,j):ℝ) = arc ω.1 i j := by
  have hf (i j) : 0 ≤ |arc ω.1 i j - ω.2 (i,j)| := abs_nonneg _
  have hs : |arc ω.1 i j - ω.2 (i,j)| < 1 :=
    (single_le_sum (fun k _ => hf i k) (mem_univ j)).trans_lt
      ((single_le_sum (fun l _ => sum_nonneg (s := univ) fun k _ => hf l k)
        (mem_univ i)).trans_lt h)
  rcases bit ω.1 i j with he|he
  · have hv : (0:ℕ) = ω.2 (i,j) := abs_nat_gap (by simpa [he] using hs)
    simp [he,← hv]
  have hv : (1:ℕ) = ω.2 (i,j) := abs_nat_gap (by simpa [he] using hs)
  simp [he,← hv]

lemma column_equal {ω : CellRow n} (h : cellError ω < 1) :
    columnTotals ω.1 = colSums ω.2 := by
  funext j
  exact abs_nat_gap ((single_le_sum (f := fun k => |(columnTotals ω.1 k:ℝ)-colSums ω.2 k|)
    (fun _ _ => abs_nonneg _) (mem_univ j)).trans_lt ((column_error ω).trans_lt h))

lemma incidence_count {ω : CellRow n} (h : cellError ω < 1) (i : Fin n) :
    (degreeCount ω.2 i:ℝ) = ∑ j, (arc ω.1 i j + arc ω.1 j i) := by
  unfold degreeCount touch
  rw [Nat.cast_sum,sum_filter,Fintype.sum_prod_type]
  have he (j k : Fin n) : (if i = j ∨ i = k then (ω.2 (j,k):ℝ) else 0) =
      (if i = j then arc ω.1 i k else 0) + (if i = k then arc ω.1 j i else 0) := by
    rw [cell_equal h]
    by_cases hj : i = j
    · subst j
      by_cases hk : i = k
      · subst k
        simp [arc]
      simp [hk]
    by_cases hk : i = k
    · subst k
      simp [hj]
    simp [hj,hk]
  simp [he,sum_add_distrib]

lemma incidence_equal {ω : CellRow n} (h : cellError ω < 1) :
    incidenceExcess ω.1 = pairs ω.2 := by
  simp only [incidenceExcess,pairs,second_falling,incidence_count h]

lemma mutual_empty {A : Digraph n} (h : mutualCount A < 1/2) : mutualCount A = 0 := by
  have hs : ∑ i, paired A i < 1 := by linarith [sum_paired A]
  have hb (i j) : both A i j < 1 :=
    (single_le_sum (fun k _ => both_nonneg A i k) (mem_univ j)).trans_lt
      ((single_le_sum (fun k _ => (paired_bound A k).1) (mem_univ i)).trans_lt hs)
  have he (i j) : both A i j = 0 := by
    have ht := hb i j
    rcases bit A i j with hx|hx <;> rcases bit A j i with hy|hy <;> simp_all only
      [both,one_mul,mul_zero,zero_mul,lt_self_iff_false]
  have hp (i) : paired A i = 0 := by simp [paired,he]
  have hm := sum_paired A
  simp only [hp,sum_const_zero] at hm
  linarith

end

end ReceiverTest.Rare
