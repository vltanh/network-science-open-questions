module

public import CliqueSubdivisions.ArrivalLawMass

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {D : Fin (m+1) → ℕ} {a : Fin (m+1) → ℝ} {j : Fin (m+1)}
    {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {w : ∀ n, Ω n → ℝ} {X : ∀ n, Ω n → Fin (m+1) → ℕ}

def observed (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (n : ℕ) := prob (w n) (fun x => E (X n x))

def errorAt (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ)
    (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (n : ℕ) :=
  observed w X E n - arrivalMass D a E

lemma observed_sum (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (j : Fin (m+1)) (E : (Fin (m+1) → ℕ) → Prop) (n K : ℕ) :
    (∑ b ∈ range K, observed w X (atCount j b E) n) =
      prob (w n) (fun x => X n x j < K ∧ E (X n x)) := by
  unfold observed prob
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : E (X n x)
  · simp only [atCount,h,and_true]
    simp [sum_ite_eq,mem_range]
  simp [atCount,h]

lemma observed_tail (hw : ∀ n x, 0 ≤ w n x) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (j : Fin (m+1)) (E : (Fin (m+1) → ℕ) → Prop) (n K : ℕ) :
    |observed w X E n - ∑ b ∈ range K, observed w X (atCount j b E) n| ≤
      prob (w n) (fun x => K ≤ X n x j) := by
  rw [observed_sum,observed,abs_of_nonneg (sub_nonneg.mpr
    (prob_mono (hw n) (fun _ h => h.2))),sub_le_iff_le_add']
  exact prob_add (hw n) (fun _ h hn => le_of_not_gt (fun hh => hn ⟨hh,h⟩))

lemma tail_small (l : ℝ) : Tendsto (tail l) atTop (𝓝 0) := by
  have h := (Histogram.atom_sum l).tendsto_sum_nat.const_sub 1
  rw [sub_self] at h
  exact h

def Tails (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (j : Fin (m+1)) (l : ℝ) :=
  ∀ K : ℕ, Tendsto (fun n => prob (w n) (fun x => K ≤ X n x j))
    atTop (𝓝 (tail l K))

variable {l : ℝ} {E : (Fin (m+1) → ℕ) → Prop}

lemma Tails.approx (ht : Tails w X j l) (hw : ∀ n x, 0 ≤ w n x)
    (ha : ∀ i, 0 ≤ a i) (D : Fin (m+1) → ℕ) (E : (Fin (m+1) → ℕ) → Prop)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n in atTop,
      |errorAt D a w X E n - ∑ b ∈ range K, errorAt D a w X (atCount j b E) n| < ε := by
  have hq := (law_sum ha D j E).tendsto_sum_nat
  obtain ⟨K,hK,hK',hr⟩ := ((eventually_gt_atTop 0).and
    (((tail_small l).eventually_lt_const (half_pos he)).and
      (Metric.tendsto_nhds.mp hq _ (half_pos he)))).exists
  rw [Real.dist_eq] at hr
  refine ⟨K,hK,?_⟩
  filter_upwards [(ht K).eventually_lt_const hK'] with n hn
  have ho := (observed_tail hw X j E n K).trans_lt hn
  unfold errorAt
  rw [sum_sub_distrib]
  exact abs_lt.mpr
    ⟨by linarith only [(abs_lt.mp ho).1,(abs_lt.mp hr).1],
      by linarith only [(abs_lt.mp ho).2,(abs_lt.mp hr).2]⟩

lemma Tails.sum_error (ht : Tails w X j l) (hw : ∀ n x, 0 ≤ w n x)
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ b, Tendsto (errorAt D a w X (atCount j b E)) atTop (𝓝 0)) :
    Tendsto (errorAt D a w X E) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,_,hk⟩ := ht.approx hw ha D E (half_pos he)
  have hs := tendsto_finsetSum (range K) (fun b _ => h b)
  rw [sum_const_zero] at hs
  filter_upwards [hk,Metric.tendsto_nhds.mp hs _ (half_pos he)] with n hn hh
  rw [Real.dist_eq,sub_zero] at hh ⊢
  exact abs_lt.mpr
    ⟨by linarith only [(abs_lt.mp hh).1,(abs_lt.mp hn).1],
      by linarith only [(abs_lt.mp hh).2,(abs_lt.mp hn).2]⟩

lemma Tails.zero_error (ht : Tails w X j l) (hw : ∀ n x, 0 ≤ w n x)
    (ha : ∀ i, 0 ≤ a i) (c : ℕ → ℝ) (hc : ∀ b, 0 ≤ c b) (hc' : c 0 = 1)
    (ho : Tendsto (errorAt D a w X E) atTop (𝓝 0))
    (h : ∀ b, Tendsto (fun n => errorAt D a w X (atCount j b E) n -
      c b * errorAt D a w X (atCount j 0 E) n) atTop (𝓝 0)) :
    Tendsto (errorAt D a w X (atCount j 0 E)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨K,hK,hk⟩ := ht.approx hw ha D E he'
  have hs := tendsto_finsetSum (range K) (fun b _ => h b)
  rw [sum_const_zero] at hs
  have hg : 1 ≤ ∑ b ∈ range K, c b := hc'.symm.le.trans
    (single_le_sum (fun b _ => hc b) (mem_range.mpr hK))
  filter_upwards [hk,Metric.tendsto_nhds.mp hs _ he',Metric.tendsto_nhds.mp ho _ he'] with n hn h₁ h₂
  rw [Real.dist_eq,sub_zero] at h₁ h₂ ⊢
  rw [sum_sub_distrib,← sum_mul] at h₁
  refine lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hg) ?_
  rw [← abs_of_nonneg (zero_le_one.trans hg),← abs_mul]
  exact abs_lt.mpr
    ⟨by linarith only [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1,(abs_lt.mp hn).2],
      by linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2,(abs_lt.mp hn).1]⟩

end

end CliqueSubdivisions.Arrival
