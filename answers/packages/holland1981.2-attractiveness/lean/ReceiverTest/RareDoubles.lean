module

public import ReceiverTest.RareMatching

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Matching

variable {x : Odds} {b : ℕ → ℝ} {R : CellRows} [∀ n, IsProbabilityMeasure (R n)]
    {k : ℕ → ℕ} {a : ℝ}

attribute [local instance] aggregate_prob

def double (j : ℕ) : ℕ := if j = 2 then 1 else 0

def doubleCount {n : ℕ} (Y : Fin n → ℕ) := ∑ j, double (Y j)

def triples {n : ℕ} (Y : Fin n → ℕ) : ℝ := ∑ j, ((Y j).descFactorial 3:ℝ)

lemma triples_nonneg {n : ℕ} (Y : Fin n → ℕ) : 0 ≤ triples Y := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma no_triples {n : ℕ} {Y : Fin n → ℕ} (ht : triples Y < 1) (j : Fin n) : Y j ≤ 2 := by
  have hh : (((Y j).descFactorial 3):ℝ) < 1 :=
    (single_le_sum (fun i _ => Nat.cast_nonneg ((Y i).descFactorial 3)) (mem_univ j)).trans_lt ht
  by_contra! h
  have h' : 0 < (Y j).descFactorial 3 := Nat.descFactorial_pos.mpr h
  exact not_lt_of_ge (show (1:ℝ) ≤ (Y j).descFactorial 3 by exact_mod_cast h') hh

omit [∀ n, IsProbabilityMeasure (R n)] in
lemma triples_moment (hc : comparable x b) (hr : cellBounds x b R) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => triples ω.2) (aggregate R n) ∧
    (∫ ω, triples ω.2 ∂aggregate R n) = n*degree x n^3 := by
  have hd := degree_pos hc hn
  have hy : HasLaw Prod.snd (poissonRow n (degree x n)) (aggregate R n) :=
    ⟨measurable_snd.aemeasurable,(hr.1 n).2.2⟩
  have he (j : Fin n) :
      HasLaw (fun ω => ω.2 j) (poissonMeasure (degree x n).toNNReal) (aggregate R n) :=
    (measurePreserving_eval (fun _ : Fin n => poissonMeasure (degree x n).toNNReal) j).hasLaw.comp hy
  have hs (j) := falling_moment hd (he j) 3
  refine ⟨integrable_finsetSum _ fun j _ => (hs j).1,?_⟩
  unfold triples
  rw [integral_finsetSum _ (fun j _ => (hs j).1)]
  simp only [(hs _).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma doubles_only (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    ∀ᶠ w in rows R k, ∀ j, w.2.2 j ≤ 2 := by
  have hp := hk.eventually (eventually_gt_atTop 0)
  have hd := degree_small hc hk hh
  have ht := hh.mul hd
  rw [mul_zero] at ht
  have hs : Tendsto (fun w : Samples k => triples w.2.2) (rows R k) (𝓝 0) := by
    apply small_nonneg (fun i => aggregate R (k i)) (fun _ ω => triples ω.2)
    · filter_upwards [hp] with i hi
      exact ⟨(triples_moment hc hr hi).1,fun _ => triples_nonneg _⟩
    refine ht.congr' ?_
    filter_upwards [hp] with i hi
    rw [(triples_moment hc hr hi).2,pow_succ]
    ring
  exact (hs.eventually (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))).mono
    fun _ h => no_triples h

lemma double_sum {n : ℕ} {Y : Fin n → ℕ} (h : ∀ j, Y j ≤ 2) :
    (∑ j, f (Y j)) = 2*Real.log 2 * doubleCount Y := by
  rw [doubleCount,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  have hh : Y j = 0 ∨ Y j = 1 ∨ Y j = 2 := by have := h j; omega
  rcases hh with he|he|he <;> norm_num [he,f,double]

lemma collision_identity {n : ℕ} {ω : Row n} {d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (he : columnTotals ω.1 = ω.2) (ht : 0 < arcCount ω.1) (hy : ∀ j, ω.2 j ≤ 2) (a : ℝ) :
    pluginDiff ω.1 - collisionShift a (doubleCount ω.2) =
      receiverGain ω.1 - poissonGain d ω.2 - 1 -
        2*(n*countMoment (sampleDegree ω.1) - a*Real.log 2) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hu : (∑ j, (ω.2 j:ℝ)) = arcCount ω.1 := by
    rw [← Nat.cast_sum]
    exact exact_total he
  have hlog : n * (sampleDegree ω.1 * Real.log (sampleDegree ω.1)) =
      f (arcCount ω.1) - arcCount ω.1 * Real.log n := by
    rw [sampleDegree,← mul_assoc,mul_div_cancel₀ _ hp.ne',Real.log_div ht.ne' hp.ne',f]
    ring
  rw [pluginDiff,collisionShift,gain_eq hn hd,gain,double_sum hy,hu,countMoment,mul_add (n:ℝ),hlog]
  ring

lemma collision_close (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    Tendsto (fun w : Samples k => pluginDiff w.2.1 - collisionShift a (doubleCount w.2.2))
      (rows R k) (𝓝 0) := by
  have hd := degree_small hc hk hh
  have hg := arc_growth hc hr hk hd ht
  have he := limit_of_negligible _ (rareExpanded x b R hc hr k hk hd ht)
  have hm := sample_moment hc hr hk ht hh _ Projection.count_small
  have hs := he.sub ((hm.sub_const (a*Real.log 2)).const_mul 2)
  rw [sub_self,mul_zero,sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [(hk.comp (row_indices R k)).eventually (eventually_gt_atTop 0),
    hg.eventually (eventually_gt_atTop 0),column_exact hr hd,doubles_only hc hr hk hh]
    with w hn h₁ h₂ h₃
  exact (collision_identity hn (degree_pos hc hn) h₂ h₁ h₃ a).symm

end

end ReceiverTest.Rare
