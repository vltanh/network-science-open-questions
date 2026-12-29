module

public import LateClique.CutRate

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}
variable {C K B x : ℝ}
open Filter Topology

lemma square_power (hj : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ (2:ℕ)]; nlinarith

lemma large_side (h : 4 ≤ n) (hj : j^2 > n) (hq : j^2 > 9) :
    ((1:ℝ)/4)^j ≤ ((1:ℝ)/2)^j * (1/n) := by
  have h₁ : 4 ≤ j := by nlinarith
  have he : (n:ℝ) ≤ 2^j := by exact_mod_cast hj.le.trans (square_power h₁)
  rw [show (1:ℝ)/4 = (1/2)*(1/2) by norm_num,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) he

lemma short_side {A : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hj : 1 ≤ j) (hm : 2*j ≤ n) (h : 2 ≤ ((n-j:ℕ):ℝ)/j) (hl : j^2 ≤ n)
    (he : A = 2*K*4^(d-1)) (hn : 0 < log n) (hN : A ≤ (log n)^(d-1))
    (hk : k < j) : (cutRate d K j n)^j ≤ (1/2)^j * (A/(log n)^(d-1))^(k+1) := by
  have hx := ratio_log hj hm h hl
  have hs : 0 < log (((n-j:ℕ):ℝ)/j) := by linarith
  have h₁ : cutRate d K j n ≤ 1/2 * (A/(log n)^(d-1)) := by
    have hh := pow_le_pow_left₀ hn.le hx (d-1)
    rw [mul_pow] at hh
    rw [cutRate,he]
    field_simp
    simpa [mul_comm] using hh
  refine (pow_le_pow_left₀ (by unfold cutRate; positivity) h₁ j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    ((div_le_one (by positivity)).mpr hN) hk) (by positivity)

lemma rate_sum_bound (hd : 2 ≤ d) (h : separatedRate d C) (hC : 0 < C)
    (hK : K = 2*C*exp 1) (hB : B = 2*K*4^(d-1))
    (hn : 9 ≤ n) (hl : 0 < log n) (hN : B ≤ (log n)^(d-1))
    (hj : k < j) (hm : 2*j ≤ n) (hc : C*j ≤ ((n-j:ℕ):ℝ))
    (h₂ : 2 ≤ ((n-j:ℕ):ℝ)/j) (hh : 4*K+2 ≤ log (((n-j:ℕ):ℝ)/j)) :
    finalMean (V:=Fin n) d (cutNumber j) ≤
      (1/2)^j * ((B/(log n)^(d-1))^(k+1) + 1/n) := by
  have hk : 0 < K := by rw [hK]; positivity
  have hb : 0 < B := by rw [hB]; positivity
  have hr := cut_rate h hC (show 1 ≤ j by omega) hm hc (by linarith)
  rw [← hK] at hr
  apply hr.trans
  rw [mul_add]
  by_cases hs : j^2 ≤ n
  · exact (short_side hb hk (by omega) hm h₂ hs hB hl hN hj).trans
      (le_add_of_nonneg_right (by positivity))
  refine (pow_le_pow_left₀ (by
    unfold cutRate
    have : 0 < log (((n-j:ℕ):ℝ)/j) := by linarith
    positivity)
    (rate_quarter hd hk hh) j).trans ?_
  exact (large_side (by omega : 4 ≤ n) (by omega : j^2 > n) (by omega)).trans
    (le_add_of_nonneg_left (by positivity))

lemma halves_sum (n : ℕ) : ∑ j ∈ range n, ((1:ℝ)/2)^j ≤ 2 := by
  have hh : ∑ j ∈ range n, ((1:ℝ)/2)^j + 2*((1:ℝ)/2)^n = 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) hh.le

lemma cutRemainder_bound {c : ℝ} (hd : 2 ≤ d) (h : separatedRate d C) (hC : 0 < C)
    (hK : K = 2*C*exp 1) (hB : B = 2*K*4^(d-1))
    (hn : 9 ≤ n) (hl : 0 < log n) (hN : B ≤ (log n)^(d-1))
    (hm : ∀ j n : ℕ, 1 ≤ j → j ≤ n → (j:ℝ) ≤ η*n →
      2*j ≤ n ∧ C*j ≤ ((n-j:ℕ):ℝ) ∧ 2 ≤ ((n-j:ℕ):ℝ)/j ∧
      4*K+2 ≤ log (((n-j:ℕ):ℝ)/j))
    (hmacro : process (V:=Fin n) d (emptyCut η) ≤ exp (-c*n)) (k : ℕ) :
    finalMean (V:=Fin n) d (remainder k η) ≤
      exp (-c*n) + 2*((B/(log n)^(d-1))^(k+1) + 1/n) := by
  have hk : 0 < K := by rw [hK]; positivity
  have hb : 0 < B := by rw [hB]; positivity
  unfold remainder
  rw [final_plus,final_sum _ cutNumber]
  refine add_le_add hmacro ?_
  let R := (B/(log n)^(d-1))^(k+1) + 1/n
  have hh (j) (hj : j ∈ middle n k η) :
      finalMean (V:=Fin n) d (cutNumber j) ≤ (1/2)^j * R := by
    obtain ⟨hj,hη⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    obtain ⟨h₃,h₄,h₅,h₆⟩ := hm j n (by omega) h₂ hη
    exact rate_sum_bound hd h hC hK hB hn hl hN h₁ h₃ h₄ h₅ h₆
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ R by unfold R; positivity)
  refine le_trans ?_ (halves_sum (n+1))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hj).1).2)

end LateClique
