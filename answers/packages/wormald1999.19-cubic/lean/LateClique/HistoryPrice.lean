module

public import LateClique.TerminalMix
public import LateClique.ComponentLimit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d t j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {I : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m} {g : Schedule k → EdgeHistory (Fin m) → ℝ}

variable {M i : ℕ} {ε x : ℝ}

def productTest (E : EdgeSet k) (g : Schedule k → EdgeHistory (Fin m) → ℝ)
    (_ : Graph (Fin m)) (w : EdgeHistory (Fin m)) := lawMean E (fun σ => g σ w)

def missed (E : EdgeSet k) (M : ℕ) := 1 - scaled E M / normalizer E

lemma missed_nonneg (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (M : ℕ) :
    0 ≤ missed E M := sub_nonneg.mpr ((div_le_one (normalizer_pos hk hd he)).mpr
      (le_ciSup (scaled_bdd hk hd he) M))

def testLower (d M : ℕ) (E : EdgeSet k) (ε : ℝ) (t : ℕ)
    (J : Graph (Fin m)) (x : ℝ) (g : Schedule k → EdgeHistory (Fin m) → ℝ) :=
  history d (M+t) J (productTest E g) - missed E M - (1 - track d (good d ε) t J x)

lemma testLower_step (s : Stage d (M+(t+1)) J) (E : EdgeSet k) (ε x : ℝ)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    testLower d M E ε (t+1) J x g =
      (∑ p ∈ options d univ J, testLower d M E ε t (link J p.1 p.2)
        (x - stepSize d J) (shiftTest g p.1 p.2)) / #(options d univ J) := by
  have hn := s.live
  have hp := s.card_pos
  have h : history d (M+(t+1)) J (productTest E g) =
      (∑ p ∈ options d univ J, history d (M+t) (link J p.1 p.2)
        (productTest E (shiftTest g p.1 p.2))) / #(options d univ J) := by
    rw [← Nat.add_assoc M t 1,history,ite_eq_left hn]
    unfold productTest shiftTest
    congr!
  unfold testLower
  rw [h,track,ite_eq_left hn]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp

lemma product_truncation (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (M : ℕ)
    {f : Schedule k → ℝ} (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) :
    tailProb E E M * (lawMean E f - missed E M) ≤ scheduleMean E E M f := by
  rcases le_total 0 (lawMean E f - missed E M) with h|h
  · have hs : tailProb E E M ≤ normalizer E / rising 0 M k := by
      rw [le_div_iff₀ (rising_pos _ _ _),mul_comm]
      exact le_ciSup (scaled_bdd hk hd he) M
    exact (mul_le_mul_of_nonneg_right hs h).trans (lawMean_lower hk hd he M hf)
  exact (mul_nonpos_of_nonneg_of_nonpos (tail_pos he (Subset.refl _) _).le h).trans
    (schedule_nonneg he (Subset.refl _) _ (fun σ => (hf σ).1))

def historyPrice (d M : ℕ) (E : EdgeSet k) (ε : ℝ) (i : ℕ) (x : ℝ) :=
  exp (-chargeAt d k M i) * exp (-(k:ℝ)*x) * exp (-(k:ℝ)*ε) * tailProb E E M

lemma historyPrice_pos (he : Target d E) (M : ℕ) (ε : ℝ) (i : ℕ) (x : ℝ) :
    0 < historyPrice d M E ε i x := by
  have := tail_pos he (Subset.refl _) M
  unfold historyPrice
  positivity

lemma historyPrice_step (he : Target d E) (s : Stage d (i+1) J) (hi : 0 < i)
    (M : ℕ) (ε x : ℝ) :
    historyPrice d M E ε (i+1) x ≤ historyPrice d M E ε i (x-stepSize d J) *
      ((#(options d univ J):ℝ) / splitCount d (emptyGraph : Graph (Fin k)) J) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (exterior_min_price s _)
    (historyPrice_pos he _ _ _ _).le)
  unfold historyPrice
  rw [mul_right_comm _ (tailProb _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (tail_pos he (Subset.refl _) M).le
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith [chargeAt_step d k M hi]

lemma base_history (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (s : ExactStage d M J)
    (ε x : ℝ) (hf : ∀ σ z, 0 ≤ g σ z ∧ g σ z ≤ 1) :
    historyPrice d M E ε M x * testLower d M E ε 0 J x g ≤
      markedRun d E (M+d*k/2) (splitGraph emptyGraph J) g := by
  have hf' := marked_nonneg d E (M+d*k/2) (splitGraph emptyGraph J)
    (g:=g) (fun σ z => (hf σ z).1)
  rcases le_total (testLower d M E ε 0 J x g) 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (historyPrice_pos he _ _ _ _).le hn).trans hf'
  by_cases h : ready d J ∧ |x| ≤ ε
  · have hprice : historyPrice d M E ε M x ≤ tailProb E E M := by
      simp only [historyPrice,chargeAt,sub_self,mul_zero,neg_zero,Real.exp_zero,one_mul]
      apply mul_le_of_le_one_left (tail_pos he (Subset.refl _) _).le
      rw [← Real.exp_add,Real.exp_le_one_iff]
      have ha := (abs_le.mp h.2).1
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    refine le_trans (mul_le_mul_of_nonneg_right hprice hn) ?_
    rw [marked_endpoint (by omega) E he s h.1, testLower, Nat.add_zero, track,good,
      ite_eq_left h,sub_self,sub_zero]
    have ha := history_mono d M J (f:=fun H z => tailProb E E M *
      (productTest E g H z - missed E M)) (g:=mixedTest E E M g)
      (fun _ z => product_truncation hk hd he M (f:=fun σ => g σ z) (fun σ => hf σ z))
    rwa [history_scale,history_sub,history_const] at ha
  apply le_trans _ hf'
  apply mul_nonpos_of_nonneg_of_nonpos (historyPrice_pos he _ _ _ _).le
  rw [testLower,Nat.add_zero,track,good,ite_eq_right h,sub_zero]
  have ha := (history_bounds d M J (f:=productTest E g) (fun _ z =>
    lawMean_range hk hd he (f:=fun σ => g σ z) (fun σ => hf σ z))).2
  linarith [missed_nonneg hk hd he M]

end LateClique
