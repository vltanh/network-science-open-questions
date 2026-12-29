module

public import LastCycles.EdgeWindow

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r t I y j : ℕ} {x h S : ℝ}
open Filter Topology

lemma short_peak (hj : j ≤ y) (d l I : ℕ) :
    (∑ M ∈ Icc j y, peakCost d l I y M^l) ≤
      unitPrice d l^l * ((y:ℝ)-j + (1+(I:ℝ))^l) / (1+(j:ℝ))^l := by
  have hi : Icc j y = insert y (Ico j y) := by
    ext i
    simp only [mem_Icc,mem_insert,mem_Ico]
    omega
  have hh (M : ℕ) (h : M ∈ Icc j y) : peakCost d l I y M^l ≤
      unitPrice d l^l * (lateFactor I y M)^l / (1+(j:ℝ))^l := by
    rw [peakCost,div_pow,mul_pow]
    have := unitPrice_nonneg d l
    have := lateFactor_pos I y M
    have hm : (j:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp h).1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hm) _)
  refine (sum_le_sum hh).trans ?_
  rw [← sum_div,← mul_sum,hi,sum_insert (by simp)]
  have he (M : ℕ) (hm : M ∈ Ico j y) : lateFactor I y M^l = 1 := by
    rw [lateFactor,ite_eq_right (mem_Ico.mp hm).2.ne,one_pow]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub hj,
    lateFactor,ite_eq_left rfl,add_comm ((1+(I:ℝ))^l)]

def edgePrice (d l : ℕ) := exp (loss d l)^l * (unitPrice d l)^l * (2*spanConstant l)

lemma edge_price_nonneg (d l : ℕ) : 0 ≤ edgePrice d l := by
  have := unitPrice_nonneg d l
  have := spanConstant_pos l
  unfold edgePrice
  positivity

lemma short_bin (hd : 1 ≤ d) (hn : 0 < n) (hj : j ≤ y)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ)) (l : ℕ) :
    exp (loss d l)^l * (∑ z : Bins l y with j ≤ peak z, binCost d l n z) ≤
      edgePrice d l * ((y:ℝ)-j + (1+(I:ℝ))^l) / (1+(j:ℝ))^l := by
  let A := univ.filter (fun z : Bins l y => j ≤ peak z)
  have h (z : Bins l y) (hz : z ∈ A) : peak z ∈ Icc j y :=
    mem_Icc.mpr ⟨(mem_filter.mp hz).2,peak_le z⟩
  have hb : (∑ z ∈ A, binCost d l n z) ≤
      unitPrice d l^l * ((y:ℝ)-j + (1+(I:ℝ))^l) / (1+(j:ℝ))^l * (2*spanConstant l) := by
    rw [← sum_fiberwise_of_maps_to h (binCost d l n)]
    refine (sum_le_sum (fun M _ => fixed_peak hd hn hy l M (A.filter fun z => peak z = M)
      (fun z hz => (mem_filter.mp hz).2))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (short_peak hj d l I)
      (mul_nonneg (by norm_num) (spanConstant_pos l).le)
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.exp_pos _).le l)).trans ?_
  unfold edgePrice
  exact le_of_eq (by ring)

lemma edge_raw (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2)
    (hn : 0 < n) (hy : 40*(I:ℝ) < n * poisson d y)
    (he : n * poisson d ((y:ℝ)+1) ≤ 40*(I:ℝ)) (hj : j ≤ y) (hs : (j:ℝ) ≤ S) :
    finalMoment d l 1 n - earlyMoment d l 1 n S ≤
      edgePrice d l * ((y:ℝ)-j + (1+(I:ℝ))^l) / (1+(j:ℝ))^l + priceRisk d l 1 I := by
  have hh := final_thaw hd hI ht hy l 1 1 le_rfl (by simp)
  have ht' := (traced_late_raw hd hl hI ht).trans (add_le_add le_rfl (short_bin hd hn hj he l))
  have s := starting_stage (Fin n) hd hI (t:=t) (by simpa only [Fintype.card_fin] using ht)
  have h := prior_prefix s hI (marked_empty _ y) hj le_rfl l
  rw [Nat.add_comm I t,ht] at h
  have hp : earlyMoment d l 1 n (j:ℝ) ≤ earlyMoment d l 1 n S :=
    runTo_time (cycles_increasing l 1) _ _ _ hs _
  simp only [earlyMoment,pow_one,one_mul] at hp hh ⊢
  linarith

lemma risk_small (hI : (l:ℝ) * log (log n) ≤ I) (hn : 0 < log n) (d : ℕ) :
    priceRisk d l 1 I ≤ (2 * cap d l) / log n^l := by
  have hh := Real.exp_le_exp.mpr (neg_le_neg hI)
  rw [Real.exp_neg ((l:ℝ)*_),Real.exp_natCast_mul,Real.exp_log hn] at hh
  simp only [priceRisk,pow_one,Nat.factorial_one,Nat.cast_one,mul_one]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (cap_nonneg _ _))

end LastCycles
