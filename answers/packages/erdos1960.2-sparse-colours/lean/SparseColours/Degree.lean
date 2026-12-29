module

public import SparseColours.Drift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

lemma slice_add {E : Type} [Fintype E] (b : E → Bool) (L i : ℕ)
    (f g : Multiset E → ℝ) : mass L (slice b i (fun x => f x + g x)) =
      mass L (slice b i f) + mass L (slice b i g) := by
  rw [← mass_add]
  apply mass_congr
  intro x _
  unfold slice
  split <;> simp

namespace Frame

variable (p : Frame V) {ε δ : ℝ}

def starSum (r j : ℕ) (u : V) := mass p.L (slice (incident u) j (p.danger r u))

def B (r j : ℕ) := avg (p.starSum r j)

lemma starSum_nn (r j : ℕ) (u : V) : 0 ≤ p.starSum r j u :=
  mass_nonneg _ (slice_nn _ _ (p.danger_nn r u))

lemma B_nn (r j : ℕ) : 0 ≤ p.B r j := avg_nonneg (p.starSum_nn r j)

lemma B_zero (r : ℕ) : p.B r 0 = 0 := by
  have hz (u : V) : p.starSum r 0 u = 0 := by
    refine (mass_congr _ ?_).trans (mass_zero _)
    intro x _
    by_cases h : degree (incident u) x = 0
    · simp [slice,h,danger,hazard,p.zero_risk (p.no_incidence h)]
    · simp [slice,h]
  simp [B,show p.starSum r 0 = fun _ => 0 from funext hz]

lemma live_cost (r : ℕ) :
    avg (fun u => mass p.L (fun x => p.live r u x * p.D r x)) ≤ p.M := by
  rw [← mass_avg p.L (fun x u => p.live r u x * p.D r x)]
  simp only [avg_mul,p.live_avg]
  exact p.bill_bound r

lemma truncate_sum (r j : ℕ) (he : 0 < ε) :
    p.B r j ≤ avg (fun u => mass p.L (slice (incident u) j (p.small r u ε))) + ε * p.M := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.live_cost r) he.le))
  rw [← mul_avg,← avg_add]
  apply avg_le
  intro u
  rw [starSum,← mass_mul,← mass_add]
  apply mass_le
  intro x
  by_cases hd : degree (incident u) x = j
  · simp only [slice,ite_eq_left hd,danger,small]
    refine (mul_le_mul_of_nonneg_left (p.clip_error r u he x) (p.off_nn _ _ _)).trans ?_
    rw [mul_add,mul_comm (p.off r u x) (ε * _),mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (p.off_le _ _ _) (p.live_nn _ _ _)) he.le)
  · simp only [slice,ite_eq_right hd,zero_add]
    exact mul_nonneg he.le (mul_nonneg (p.live_nn _ _ _) (p.D_nn _ _))

lemma mark_small (r j : ℕ) (u : V) (he : 0 < ε) (he1 : ε ≤ 1) :
    (j+1:ℝ) * mass p.L (slice (incident u) (j+1) (p.small r u ε)) ≤
      p.A * (p.starSum r j u + p.starSum (r-1) j u +
        20 * (((j:ℝ)+1) * term p.A j * top ε * p.Q)) := by
  refine (slice_mark _ _ _ (p.small_nn r u ε)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (slice_le _ _ _ (fun x _ => p.small_insert r u he he1 x)) (Nat.cast_nonneg _)).trans ?_
  rw [slice_mul,slice_add,slice_add,slice_mul,← mul_assoc]
  have hm (s : ℕ) : mass (p.L-1) (slice (incident u) j (p.danger s u)) ≤
      p.starSum s j u :=
    mass_mono (slice_nn _ _ (p.danger_nn _ _)) (Nat.sub_le _ 1)
  refine mul_le_mul p.hL (add_le_add (add_le_add (hm r) (hm (r-1)))
    (mul_le_mul_of_nonneg_left (p.growth_mass r j u he) (by norm_num))) ?_ p.apos.le
  exact add_nonneg (add_nonneg (mass_nonneg _ (slice_nn _ _ (p.danger_nn _ _)))
    (mass_nonneg _ (slice_nn _ _ (p.danger_nn _ _))))
      (mul_nonneg (by norm_num) (mass_nonneg _ (slice_nn _ _ (p.growth_nn _ _ he))))

lemma B_step (r j : ℕ) (he : 0 < ε) (he1 : ε ≤ 1) :
    (j+1:ℝ) * p.B r (j+1) ≤
      (j+1:ℝ) * (ε * p.M) + p.A * (p.B r j + p.B (r-1) j +
        20 * (((j:ℝ)+1) * term p.A j * top ε * p.Q)) := by
  have := p.inhabited
  refine (mul_le_mul_of_nonneg_left (p.truncate_sum r (j+1) he) (by positivity :
    0 ≤ (j+1:ℝ))).trans ?_
  rw [mul_add,add_comm]
  have hh := avg_le (fun u => p.mark_small r j u he he1)
  simp only [mul_avg,avg_add,avg_const] at hh
  exact add_le_add le_rfl hh


lemma top_shrink (hδ : 0 < δ) (j : ℕ) :
    ((j:ℝ)+1) * top (δ / (j+1).factorial) ≤ (8:ℝ)^j * (top δ + 1) := by
  let n := j+1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : 0 < (n:ℝ) := by positivity
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hf' : 0 < (n.factorial:ℝ) := zero_lt_one.trans_le hf
  have hlog : top (δ / n.factorial) ≤ top δ + (n:ℝ)^2 := by
    have hl : Real.log (n.factorial:ℝ) ≤ (n:ℝ)^2 := by
      refine (Real.log_le_log hf' (show (n.factorial:ℝ) ≤ n^n by
        exact_mod_cast Nat.factorial_le_pow n)).trans ?_
      rw [Real.log_pow]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn') hn'.le,hn'.le]
    unfold top
    refine le_trans ?_ (add_le_add le_rfl hl)
    rw [← Real.log_mul (by positivity) hf'.ne']
    apply Real.log_le_log (by positivity)
    field_simp
    nlinarith
  have hpow : (n:ℝ)^3 ≤ (8:ℝ)^j := by
    have hh : (n:ℝ) ≤ (2:ℝ)^j := by
      exact_mod_cast (Nat.lt_two_pow_self (n := j))
    refine (pow_le_pow_left₀ (by positivity) hh 3).trans_eq ?_
    rw [← pow_mul,mul_comm, pow_mul]
    norm_num
  rw [← Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_left hlog hn'.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow (add_nonneg (top_nn hδ) zero_le_one))
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  rw [pow_one] at hc
  linarith only [mul_le_mul_of_nonneg_right hc (top_nn hδ)]

def scale (δ : ℝ) := δ * p.M + (top δ + 1) * p.Q

lemma scale_left (hδ : 0 < δ) : δ * p.M ≤ p.scale δ :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg (top_nn hδ) zero_le_one) p.Q_nn)

lemma scale_right (hδ : 0 < δ) : (top δ + 1) * p.Q ≤ p.scale δ :=
  le_add_of_nonneg_left (mul_nonneg hδ.le p.M_nn)

lemma scale_Q (hδ : 0 < δ) : p.Q ≤ p.scale δ :=
  (le_mul_of_one_le_left p.Q_nn (le_add_of_nonneg_left (top_nn hδ))).trans (p.scale_right hδ)

lemma scale_nn (hδ : 0 < δ) : 0 ≤ p.scale δ := p.Q_nn.trans (p.scale_Q hδ)

lemma rescale (hδ : 0 < δ) (j : ℕ) :
    (j+1:ℝ) * term p.A j * top (δ / (j+1).factorial) * p.Q ≤
      term (23*p.A) j * p.scale δ := by
  rw [mul_right_comm ((j:ℝ)+1)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (top_shrink hδ j)
    (term_nn p.apos.le j)) p.Q_nn).trans ?_
  rw [mul_right_comm ((8:ℝ)^j),times_term,mul_assoc]
  exact mul_le_mul (term_mono (by have := p.apos; positivity)
    (by linarith only [p.apos]) _) (p.scale_right hδ)
      (mul_nonneg (add_nonneg (top_nn hδ) zero_le_one) p.Q_nn)
        (term_nn (by have := p.apos; positivity) _)

lemma shrink_step (hδ : 0 < δ) (j : ℕ) :
    (j+1:ℝ) * (δ / (j+1).factorial * p.M) ≤ term (23*p.A) j * p.scale δ := by
  have he : (j+1:ℝ) * (δ / (j+1).factorial * p.M) = term 1 j * (δ * p.M) := by
    simp only [term,one_pow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  rw [he]
  exact mul_le_mul (term_mono zero_le_one (by linarith only [p.ha]) _)
    (p.scale_left hδ) (mul_nonneg hδ.le p.M_nn) (term_nn (by linarith only [p.ha]) _)

lemma B_bound (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r j : ℕ) :
    p.B r j ≤ term (23*p.A) j * p.scale δ := by
  induction j generalizing r with
  | zero => simpa [p.B_zero] using p.scale_nn hδ
  | succ j ih =>
    have he : 0 < δ / (j+1).factorial := by positivity
    have he1 : δ / (j+1).factorial ≤ 1 := div_le_one_of_le₀ (hδ1.trans (by
      exact_mod_cast Nat.factorial_pos (j+1))) (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
    refine (p.B_step r j he he1).trans ?_
    refine (add_le_add (p.shrink_step hδ j) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (ih r) (ih (r-1))) (mul_le_mul_of_nonneg_left
        (p.rescale hδ j) (by norm_num))) p.apos.le)).trans ?_
    rw [← mul_assoc ((j:ℝ)+1),term_step]
    have hp := mul_nonneg (term_nn (by linarith only [p.apos] : 0 ≤ 23*p.A) j)
      (p.scale_nn hδ)
    linarith only [mul_le_mul_of_nonneg_right p.ha hp]

end Frame

end SparseColours.Occ
