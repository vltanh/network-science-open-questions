module

public import ReceiverTest.DyadGain

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {n : ℕ}

lemma integrable_graph (P : Measure (Row n)) [IsProbabilityMeasure P] (f : Digraph n → ℝ) :
    Integrable (fun ω => f ω.1) P :=
  (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (measurable_fst.aemeasurable (μ := P))).mp Integrable.of_finite

lemma degree_pos {x : Odds} {b : ℕ → ℝ} (hc : comparable x b) (hn : 0 < n) :
    0 < degree x n := by
  obtain ⟨_,_,_,_,h⟩ := hc
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp (h n hn).1

private lemma meanArc (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hl : coupled x b P) (i j : Fin n) :
    (∫ ω, arc ω.1 i j ∂P n) = if i = j then 0 else arcProb (x n i) (x n j) (b n) := by
  by_cases hij : i = j
  · simp [arc,hij]
  rw [ite_eq_right hij]
  let E (u : Bool) := {ω : Row n | ω.1 i j = true ∧ ω.1 j i = u}
  have hd : Disjoint (E false) (E true) := Set.disjoint_left.mpr fun _ h k =>
    Bool.false_ne_true (h.2.symm.trans k.2)
  have he : (fun ω : Row n => arc ω.1 i j) = (E false ∪ E true).indicator (1 : Row n → ℝ) := by
    funext ω
    simp only [arc,ite_eq_right hij,Set.indicator,E,Set.mem_union,Set.mem_ofPred_eq,Pi.one_apply]
    cases ω.1 i j <;> cases ω.1 j i <;> simp
  rw [he,integral_indicator_one MeasurableSet.of_discrete,
    measureReal_union hd MeasurableSet.of_discrete]
  dsimp only [E]
  rw [(hl n).2.1 i j hij,(hl n).2.1 i j hij]
  simp [dyadWeight,arcProb]
  ring

private lemma off_mono (f g : Fin n → Fin n → ℝ) (h : ∀ i j, f i j ≤ g i j) :
    off f ≤ off g := by
  unfold off
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> [exact le_rfl; exact h _ _]

private lemma off_scale (a : ℝ) (f : Fin n → Fin n → ℝ) :
    off (fun i j => a * f i j) = a * off f := by simp [off,mul_sum,mul_ite]

private lemma off_abs (f : Fin n → Fin n → ℝ) :
    |off f| ≤ off (fun i j => |f i j|) := by
  unfold off
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  split <;> simp

private lemma off_rows (u : Fin n → ℝ) :
    off (fun i _ => u i) = ((n:ℝ)-1) * ∑ i, u i := by
  have h := mainDiagonal (fun i (_ : Fin n) => u i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  linarith only [h]

private lemma arc_bounds (x y q b C : ℝ) (hc : 0 < C) (_hq : 0 < q) (hcq : q ≤ C)
    (hb : 0 < b) (hbc : b ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ C*q) (hyy : y ≤ C*q) :
    let B := 1+C^2+C^2+C^5
    let U := 1+C^3
    let K := C^2+2*C+C^4
    x ≤ B * arcProb x y b ∧ arcProb x y b ≤ U*x ∧ |arcProb x y b - x| ≤ K*q*x := by
  intro B U K
  have hx' : x ≤ C^2 := hxx.trans (by rw [sq]; gcongr)
  have hy' : y ≤ C^2 := hyy.trans (by rw [sq]; gcongr)
  have hby : b*y ≤ C^3 := by rw [show C^3=C*C^2 by ring]; gcongr
  have hc₁ : b*y ≤ C^2*q := by
    rw [show C^2*q=C*(C*q) by ring]; gcongr
  have hc₂ : b*x*y ≤ C^4*q := by
    rw [show C^4*q=C*C^2*(C*q) by ring]; gcongr
  have hc₃ : b*x*y ≤ C^5 := hc₂.trans (by rw [pow_succ C 4]; gcongr)
  let s := 1+x+y+b*x*y
  have hs : 1 ≤ s := by unfold s; linarith [show 0 ≤ b*x*y by positivity]
  have hs' : 0 < s := one_pos.trans_le hs
  have hm : s ≤ B := by unfold s B; linarith
  change x ≤ B*(x*(1+b*y)/s) ∧ x*(1+b*y)/s ≤ U*x ∧ |x*(1+b*y)/s-x| ≤ K*q*x
  refine ⟨?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ hs']
    calc
      x*s ≤ x*B := by gcongr
      _ ≤ B*(x*(1+b*y)) := by
        have : 0 ≤ B*x*(b*y) := by unfold B; positivity
        linarith only [this]
  · apply le_trans (div_le_self (by positivity) hs)
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hby _) hx
  · rw [show x*(1+b*y)/s-x=(1+b*y-s)*x/s by field_simp, abs_div,abs_of_pos hs',
      abs_mul,abs_of_nonneg hx]
    refine (div_le_self (by positivity) hs).trans (mul_le_mul_of_nonneg_right ?_ hx)
    unfold K s
    rw [abs_le]
    constructor <;> linarith only [hc₁,hc₂,hxx,hyy,hx,hy,
      show 0 ≤ b*x*y by positivity,show 0 ≤ b*y by positivity,
      show 0 ≤ C^2*q by positivity,show 0 ≤ C^4*q by positivity,show 0 ≤ C*q by positivity]

/-- Each off-diagonal marginal follows by summing the dyad masses. See `eq:arc`. -/
theorem degreeFormula (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hl : coupled x b P) (n : ℕ) :
    expectedDegree (P n) = off (fun i j => arcProb (x n i) (x n j) (b n)) / n := by
  unfold expectedDegree arcCount off
  rw [integral_finsetSum _ (fun i _ => integrable_graph (P n) (fun A => ∑ j, arc A i j))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_graph (P n) (fun A => arc A i j))]
  refine sum_congr rfl fun j _ => ?_
  rw [meanArc x b P hl i j]
  split <;> rfl

/-- Expected degree is comparable to the odds sum and admits a second-order error bound. See `eq:class`. -/
theorem degreeComparison (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      degree x n ≤ C * expectedDegree (P n) ∧ expectedDegree (P n) ≤ C * degree x n ∧
      |expectedDegree (P n) - degree x n| ≤ C * (degree x n + degree x n ^ 2) / n := by
  obtain ⟨c,C,hc,hC,hx⟩ := hc
  have cpos := one_pos.trans_le hC
  let B := 1+C^2+C^2+C^5
  let U := 1+C^3
  let K := C^2+2*C+C^4
  let L := 2*B+U+K+1
  have hb : 0 < B := by unfold B; positivity
  have hu : 0 < U := by unfold U; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨L,by unfold L; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < n := by omega
  have h₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnℝ : 0 < (n:ℝ) := by positivity
  let d := degree x n
  let q := d / n
  let p := fun i j => arcProb (x n i) (x n j) (b n)
  obtain ⟨hq,hq',hb₁,hb₂,hh⟩ := hx n hn'
  have hd : 0 < d := (div_pos_iff_of_pos_right hnℝ).mp hq
  have hq₀ : 0 < q := hq
  have hp₁ (i) : 0 ≤ x n i := (mul_pos hc hq).le.trans (hh i).1
  have estimates (i j) : x n i ≤ B * p i j ∧ p i j ≤ U * x n i ∧
      |p i j - x n i| ≤ K*q*x n i :=
    arc_bounds _ _ _ _ _ cpos hq hq' (hc.trans_le hb₁) hb₂
      (hp₁ i) (hp₁ j) (hh i).2 (hh j).2
  have h₁ : ((n:ℝ)-1)*d ≤ B * off p := by
    unfold d degree
    rw [← off_rows,← off_scale]
    exact off_mono _ _ fun i j => (estimates i j).1
  have h₂' : off p ≤ U * (((n:ℝ)-1)*d) := by
    unfold d degree
    rw [← off_rows,← off_scale]
    exact off_mono _ _ fun i j => (estimates i j).2.1
  have h₃ : |off p - ((n:ℝ)-1)*d| ≤ K*q*(((n:ℝ)-1)*d) := by
    unfold d degree
    rw [← off_rows,← offSub,← off_scale]
    exact (off_abs _).trans (off_mono _ _ fun i j => (estimates i j).2.2)
  rw [degreeFormula x b P hl]
  change d ≤ L * (off p / n) ∧ off p / n ≤ L * d ∧ |off p / n - d| ≤ L*(d+d^2)/n
  have hp : 0 ≤ off p := by
    apply nonneg_of_mul_nonneg_right _ hb
    exact (mul_nonneg (by linarith) hd.le).trans h₁
  refine ⟨?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ hnℝ]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hd.le,
      mul_le_mul_of_nonneg_right (show 2*B ≤ L by unfold L; linarith) hp]
  · rw [div_le_iff₀ hnℝ]
    linarith only [h₂',mul_pos hu hd,
      mul_le_mul_of_nonneg_right (show U ≤ L by unfold L; linarith) (mul_pos hd hnℝ).le]
  · have h₄ : K*q*(((n:ℝ)-1)*d) ≤ K*d^2 := by
      calc
        _ ≤ K*q*((n:ℝ)*d) := by gcongr; linarith
        _ = K*d^2 := by unfold q; field_simp
    rw [show off p / n - d = (off p - ((n:ℝ)-1)*d - d) / n by field_simp; ring,
      abs_div,abs_of_pos hnℝ]
    apply div_le_div_of_nonneg_right _ hnℝ.le
    apply (abs_sub _ _).trans
    rw [abs_of_pos hd]
    linarith only [h₃,h₄,
      mul_le_mul_of_nonneg_right (show K ≤ L by unfold L; linarith) (sq_nonneg d),
      mul_le_mul_of_nonneg_right (show 1 ≤ L by unfold L; linarith) hd.le]

end ReceiverTest
