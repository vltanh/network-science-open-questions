module

public import SparseColours.AllTimes

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {E : Type} [Fintype E] [Nonempty E] {L K : ℕ}

def forward (F : Multiset E → ℝ) (L : ℕ) (x : Multiset E) :=
  ∑ i ∈ range L, draws F i x

def pathSquare (F : Multiset E → ℝ) (L : ℕ) (x : Multiset E) :=
  avg (fun ω : Fin L → E => total F x ω ^ 2)

omit [Nonempty E] in
lemma forward_nonneg {F : Multiset E → ℝ} (hf : ∀ x, 0 ≤ F x) (L : ℕ) (x : Multiset E) :
    0 ≤ forward F L x := sum_nonneg fun _ _ => draws_nonneg hf _ _

omit [Nonempty E] in
lemma forward_mono {F : Multiset E → ℝ} (hf : ∀ x, 0 ≤ F x) (x : Multiset E) :
    Monotone (fun L => forward F L x) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => draws_nonneg hf _ _

omit [Nonempty E] in
lemma forward_step (F : Multiset E → ℝ) (L : ℕ) (x : Multiset E) :
    forward F (L+1) x = F x + avg (fun e => forward F L (e ::ₘ x)) := by
  unfold forward
  rw [sum_range_succ',avg_sum,add_comm]
  rfl

lemma mean_total (F : Multiset E → ℝ) (L : ℕ) (x : Multiset E) :
    avg (fun ω : Fin L → E => total F x ω) = forward F (L+1) x := by
  induction L generalizing x with
  | zero => simp [total,history,forward,draws]
  | succ L ih =>
    rw [avg_prepend,forward_step]
    simp only [total_prepend,avg_add,avg_const,ih]

lemma square_step (F : Multiset E → ℝ) (L : ℕ) (x : Multiset E) :
    pathSquare F (L+1) x = F x ^ 2 +
      2 * F x * avg (fun e => forward F (L+1) (e ::ₘ x)) +
      avg (fun e => pathSquare F L (e ::ₘ x)) := by
  unfold pathSquare
  rw [avg_prepend]
  simp only [total_prepend,add_sq,avg_add,avg_const,mul_avg,mean_total]

lemma square_dom {F : Multiset E → ℝ} (hf : ∀ x, 0 ≤ F x) (K L : ℕ) (x : Multiset E) :
    forward (fun y => F y * forward F L y) K x ≤ pathSquare F (K+L) x := by
  induction K generalizing x with
  | zero =>
    unfold forward
    rw [range_zero,sum_empty]
    exact avg_nonneg fun _ => sq_nonneg _
  | succ K ih =>
    rw [forward_step,Nat.succ_add,square_step]
    refine add_le_add ?_ (avg_le fun e => ih (e ::ₘ x))
    refine (mul_le_mul_of_nonneg_left (forward_mono hf x
      (by omega : L ≤ K+L+2)) (hf _)).trans ?_
    dsimp only
    rw [forward_step F (K+L+1)]
    have hh := avg_nonneg (fun e => forward_nonneg hf (K+L+1) (e ::ₘ x))
    linarith only [mul_nonneg (hf x) hh]

variable (q : ℕ) [NeZero q]

lemma hazard_survival (hn : 2 ≤ Fintype.card V) (r : ℕ) {x y : Graph V} (h : x ≤ y) :
    avg (charged q r x) * feasible q r y ≤ activity q r x * activity q r y := by
  by_cases hy : opt q y ≤ r
  · rw [feasible,ite_eq_left hy,mul_one]
    refine (charged_bound q hn r x).trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (activity_nonneg _ _ _)
    simp only [activity,feasible,ite_eq_left hy,ite_eq_left ((opt_mono q h).trans hy),mul_one]
    exact stage_mono q r h
  · rw [feasible,ite_eq_right hy,mul_zero]
    exact mul_nonneg (activity_nonneg _ _ _) (activity_nonneg _ _ _)

lemma restart_bound (hn : 2 ≤ Fintype.card V) (r K L : ℕ) :
    restartPart V q r K L ≤ pathSquare (activity q r) (K+L) (0 : Graph V) := by
  have := pair_nonempty hn
  refine le_trans ?_ (square_dom (activity_nonneg q r) K L (0 : Graph V))
  apply sum_le_sum
  intro m _
  apply draws_le
  intro x
  unfold forward
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← last_avg,← last_avg (activity q r),← mul_avg,← mul_avg]
  exact avg_le fun ω => hazard_survival q hn r (last_le x ω)


lemma restart_increasing (V : Type) [Fintype V] (r : ℕ) {M M' L L' : ℕ}
    (hm : M ≤ M') (hl : L ≤ L') : restartPart V q r M L ≤ restartPart V q r M' L' := by
  refine le_trans (b:=restartPart V q r M L') ?_ ?_
  · exact sum_le_sum fun _ _ => draws_le (fun x =>
      mul_le_mul_of_nonneg_left (forward_mono (feasible_nonneg q r) x hl)
        (avg_nonneg (charged_nonneg _ _ _))) _ _
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ => draws_nonneg
      (fun x => mul_nonneg (avg_nonneg (charged_nonneg q r x))
        (forward_nonneg (feasible_nonneg q r) L' x)) _ _

open Filter Topology

lemma exit_certain (hn : 2*q ≤ Fintype.card V) {R r : ℕ} (hr : r ≤ R * Fintype.card V) :
    Tendsto (fun m => draws (feasible q r) m (0 : Graph V)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (slope_pos q) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun m => draws_nonneg (feasible_nonneg _ _) m _) ?_
  filter_upwards [eventually_ge_atTop (longCap q R * Fintype.card V)] with m hm
  have hh := full_tail q hn hr hm
  rw [last_avg,neg_mul] at hh
  exact hh

lemma restart_limit (V : Type) [Fintype V] (r : ℕ) {C : ℝ}
    (h : ∀ m, restartPart V q r m m ≤ C) :
    ∃ s : ℝ, s ≤ C ∧ IsLUB (Set.range (fun p : ℕ × ℕ =>
      restartPart V q r p.1 p.2)) s ∧
        Tendsto (fun m => restartPart V q r m m) atTop (𝓝 s) := by
  let f (m : ℕ) := restartPart V q r m m
  have h₀ : C ∈ upperBounds (Set.range f) := by
    rintro _ ⟨m,rfl⟩
    exact h m
  have hb : BddAbove (Set.range f) := ⟨C,h₀⟩
  have hm : Monotone f := fun _ _ hh => restart_increasing q V r hh hh
  have hs := isLUB_ciSup hb
  refine ⟨_,hs.2 h₀,⟨?_,?_⟩,tendsto_atTop_ciSup hm hb⟩
  · rintro _ ⟨⟨m,l⟩,rfl⟩
    exact (restart_increasing q V r (le_max_left m l) (le_max_right m l)).trans
      (hs.1 (Set.mem_range_self (max m l)))
  · intro x hx
    refine hs.2 ?_
    rintro _ ⟨m,rfl⟩
    exact hx ⟨(m,m),rfl⟩

theorem restart_mean (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      Tendsto (fun m => draws (feasible q r) m (0 : Multiset (Pair V))) atTop (𝓝 0) ∧
      ∃ s : ℝ, s ≤ C ∧ IsLUB (Set.range (fun p : ℕ × ℕ =>
        restartPart V q r p.1 p.2)) s ∧
      Tendsto (fun m => restartPart V q r m m) atTop (𝓝 s) := by
  obtain ⟨t,B,ht,hB,he⟩ := uniform_occupation q hq R
  refine ⟨2*B/t^2,by positivity,?_⟩
  intro V _ hn r hr
  have hn' : 2 ≤ Fintype.card V := by omega
  refine ⟨exit_certain q hn hr,restart_limit q V r ?_⟩
  intro m
  refine (restart_bound q hn' r m m).trans ?_
  let f := fun ω : Fin (m+m) → Pair V => total (activity q r) 0 ω
  have h (ω : Fin (m+m) → Pair V) : t^2 * f ω ^ 2 ≤ 2 * Real.exp (t * f ω) := by
    have hf : 0 ≤ f ω := sum_nonneg fun _ _ => activity_nonneg _ _ _
    have hh := Real.pow_div_factorial_le_exp _ (mul_nonneg ht.le hf) 2
    norm_num [Nat.factorial,mul_pow] at hh
    linarith only [hh]
  have hh := avg_le h
  rw [mul_avg,mul_avg] at hh
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left ((he hn r hr).1 _) (by norm_num))

end SparseColours.Occ
