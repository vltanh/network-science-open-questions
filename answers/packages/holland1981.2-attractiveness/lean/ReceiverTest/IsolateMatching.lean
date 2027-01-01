module

public import ReceiverTest.IsolateRectangle

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Digraph n} {k : ℝ}

structure Match (A : Digraph n) (k : ℝ) : Prop where
  total : arcCount A = k
  empty : incidenceExcess A = 0

namespace Match

variable (h : Match A k)
include h

lemma rows (i) : out A i = 0 ∨ out A i = 1 := by
  have hb := (single_le_sum (s := univ) (f := fun j => excess (out A j))
    (fun j _ => excess_nonneg (out_integral A j)) (mem_univ i)).trans (incidence_bounds A).1
  rw [h.empty] at hb
  simpa only [excess,mul_eq_zero,sub_eq_zero] using
    hb.antisymm (excess_nonneg (out_integral A i))

lemma cols (i) : incoming A i = 0 ∨ incoming A i = 1 := by
  have hb := (single_le_sum (s := univ) (f := fun j => excess (incoming A j))
    (fun j _ => excess_nonneg (in_integral A j)) (mem_univ i)).trans (incidence_bounds A).2.1
  rw [h.empty] at hb
  simpa only [excess,mul_eq_zero,sub_eq_zero] using
    hb.antisymm (excess_nonneg (in_integral A i))

lemma separated (i) : out A i = 0 ∨ incoming A i = 0 := by
  have h₀ (j) := mul_nonneg (out_nonneg A j) (in_nonneg A j)
  have hb := (single_le_sum (s := univ) (fun j _ => h₀ j) (mem_univ i)).trans
    (incidence_bounds A).2.2
  rw [h.empty] at hb
  exact mul_eq_zero.mp (hb.antisymm (h₀ i))

lemma no_pairs : mutualCount A = 0 := by
  have hp (i) : paired A i = 0 := by
    obtain ⟨hn,hu,hv⟩ := paired_bound A i
    rcases h.separated i with he|he <;> linarith
  have he := sum_paired A
  simp only [hp,sum_const_zero] at he
  linarith

def full (h : Match A k) (hk : 1 ≤ k) : Rect n where
  u := out A
  d := incoming A
  k := k
  m := k
  hm := hk
  row := h.rows
  col := h.cols
  disj := h.separated
  su := h.total
  sd := (sum_incoming A).trans h.total

def sender (h : Match A k) (hn : 1 ≤ (n:ℝ)-k) : Rect n where
  u := out A
  d := fun i => 1-out A i
  k := k
  m := n-k
  hm := hn
  row := h.rows
  col := by
    intro i
    rcases h.rows i with he|he <;> simp [he]
  disj := by
    intro i
    rcases h.rows i with he|he <;> simp [he]
  su := h.total
  sd := by
    rw [sum_sub_distrib]
    change (∑ _ : Fin n, (1:ℝ)) - arcCount A = _
    simp [h.total]

lemma full_bound_upper (hk : 1 ≤ k) : fullSup A ≤ k*value k := by
  apply full_le h.no_pairs
  intro r t a hr ht ha
  have hp : 0 < k := zero_lt_one.trans_le hk
  have hb := (h.full hk).upper r t a hr ht ha
  simpa only [full,div_self hp.ne',one_mul] using hb

lemma full_bound_lower (hk : 1 ≤ k) (z : ℝ) (hz : 0 < z) :
    k*(Real.log z-k*Real.log (1+z)) ≤ fullSup A := by
  have hb := independent_lower A (out A) (fun i => incoming A i*z)
    (fun i => ⟨out_nonneg A i,id⟩)
    (fun i => ⟨mul_nonneg (in_nonneg A i) hz.le,fun hi => mul_pos hi hz⟩)
  have he := (h.full hk).independent_fit z
  simp only [full] at he
  rw [he] at hb
  linarith

lemma full_exact (hk : 1 ≤ k) : fullSup A = k*value k := by
  refine le_antisymm (h.full_bound_upper hk) ?_
  rcases hk.eq_or_lt with rfl|hk'
  · rw [value_one,mul_zero]
    by_contra! hn
    let δ := -fullSup A/2
    have hd : 0 < δ := by unfold δ; linarith
    have hl := h.full_bound_lower le_rfl (1/δ) (by positivity)
    rw [one_mul,one_mul,show 1+1/δ = (1+δ)/δ by field_simp;ring,
      Real.log_div one_ne_zero hd.ne',Real.log_div (by positivity) hd.ne',Real.log_one] at hl
    have hs := Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)
    unfold δ at hs hl
    linarith
  rw [← bernoulli_fit hk']
  exact h.full_bound_lower hk _ (div_pos one_pos (sub_pos.mpr hk'))

lemma sender_upper (hn : 1 ≤ (n:ℝ)-k) : senderSup A ≤ k * value (n-k) := by
  let R := h.sender hn
  apply sender_le h.no_pairs (fun j => R.k/R.m*R.d j)
  intro r a hr ha
  exact R.upper r (fun _ => 1) a hr (fun _ => one_pos) ha

lemma sender_estimate (hn : 2*(k+1) ≤ (n:ℝ)) :
    0 ≤ senderSup A + k*Real.log n + k ∧
    senderSup A + k*Real.log n + k ≤ 2*k*(k+1)/n := by
  have hk : 0 ≤ k := h.total ▸ arcCount_nonneg A
  have hp : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hu (i) : f (out A i) = 0 := by rcases h.rows i with he|he <;> simp [f,he]
  have hl := sender_value A hp
  simp only [senderValue,hu,sum_const_zero,h.total] at hl
  refine ⟨by linarith,?_⟩
  have h₁ := h.sender_upper (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (row_tail hk hn) hk
  rw [← mul_div_assoc,← mul_assoc,mul_comm k (2:ℝ)] at h₂
  linarith

end Match

end

end ReceiverTest.Isolate
