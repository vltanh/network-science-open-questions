module

public import LateClique.HistoryPrice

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

lemma marked_outer (s : Stage d i J) (E : EdgeSet k) (t : ℕ)
    (hf : ∀ σ z, 0 ≤ g σ z) :
    (∑ p ∈ options d univ J, markedRun d E t
      (splitGraph emptyGraph (link J p.1 p.2)) (shiftTest g p.1 p.2)) /
      splitCount d (emptyGraph : Graph (Fin k)) J ≤
        markedRun d E (t+1) (splitGraph emptyGraph J) g := by
  let I := (emptyGraph : Graph (Fin k))
  let f := branch d E t (splitGraph I J) g
  have h := split_sum d I J f (branch_symm _ _ _ _ _)
  rw [marked_step (split_nonempty s I),split_count,h]
  apply div_le_div_of_nonneg_right _ (split_pos s I).le
  have hn := branch_nonneg d E t (splitGraph I J) hf
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hn _ _)))
  apply le_trans _ (le_add_of_nonneg_left (sum_nonneg fun _ _ => hn _ _))
  exact le_of_eq (sum_congr rfl fun p _ => (branch_right d E t I J g p.1 p.2).symm)

lemma prefix_history (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (hM : 100*d^2 ≤ M)
    (s : ExactStage d (M+t) J) (ε x : ℝ) (hf : ∀ σ z, 0 ≤ g σ z ∧ g σ z ≤ 1) :
    historyPrice d M E ε (M+t) x * testLower d M E ε t J x g ≤
      markedRun d E (M+t+d*k/2) (splitGraph emptyGraph J) g := by
  induction t generalizing J x g with
  | zero => exact base_history hk hd he s ε x hf
  | succ t ih =>
    have hi := hM.trans (Nat.le_add_right M t)
    have hi' : 0 < M+t := lt_of_lt_of_le (by positivity) hi
    have st := s.stage (by omega) (hM.trans (Nat.le_add_right _ _))
    rcases le_total (testLower d M E ε (t+1) J x g) 0 with hn|hn
    · exact (mul_nonpos_of_nonneg_of_nonpos (historyPrice_pos he _ _ _ _).le hn).trans
        (marked_nonneg _ _ _ _ (fun σ z => (hf σ z).1))
    rw [show M+(t+1)+d*k/2=M+t+d*k/2+1 by omega]
    apply le_trans _ (marked_outer st _ _ (fun σ z => (hf σ z).1))
    apply le_trans (mul_le_mul_of_nonneg_right (historyPrice_step he st hi' M ε x) hn)
    let I := (emptyGraph : Graph (Fin k))
    have h (p : Fin m × Fin m) (hp : p ∈ options d univ J) :=
      ih (g:=shiftTest g p.1 p.2) (s.next hp) (x-stepSize d J) (fun σ z => hf σ _)
    apply le_trans _ (div_le_div_of_nonneg_right (sum_le_sum h) (split_pos st I).le)
    rw [testLower_step st,← mul_sum]
    have hp := st.card_pos
    exact le_of_eq (by unfold I; field_simp; rw [mul_comm]; rfl)

lemma marked_horizon (hem : Even (d*m)) (E : EdgeSet k)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    markedMean d E g =
      markedRun d E (d*m/2+d*k/2) (splitGraph emptyGraph emptyGraph) g := by
  rw [markedMean,historyMean,markedRun,empty_split,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_fin,Nat.mul_add]
  have hh := Nat.two_mul_div_two_of_even hem
  congr 1
  omega

def historyError (d : ℕ) (E : EdgeSet k) (m M : ℕ) (ε : ℝ) :=
  missed E M + (1 - clockSuccess d m M ε)

def historyFactor (d : ℕ) (E : EdgeSet k) (M : ℕ) (ε : ℝ) :=
  exp (-stageCost d k M) * exp (-(k:ℝ)*ε) * scaledTarget d k M (tailProb E E M)

lemma history_comparison (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (hem : Even (d*m))
    (hn : 1 < m) (hM : 100*d^2 ≤ M) (hm : M ≤ d*m/2) (ε : ℝ)
    (hf : ∀ σ z, 0 ≤ g σ z ∧ g σ z ≤ 1) :
    historyFactor d E M ε * (independentMean d E g - historyError d E m M ε) ≤
      costScale d m ^ k * markedMean d E g := by
  let t := d*m/2-M
  let J := (emptyGraph : Graph (Fin m))
  have ht : M+t = d*m/2 := by unfold t; omega
  have hs : ExactStage d (M+t) J := start_exact (Fin m) (d:=d)
    (by simpa using hem) (by rw [Fintype.card_fin]; omega)
  have hp : 1 ≤ M := le_trans (show 0 < 100*d^2 by positivity) hM
  have hcost := center_power d k hn hp
  have hc := prefix_history hk hd he hM hs ε (center d m M) hf
  have hb : testLower d M E ε t J (center d m M) g =
      independentMean d E g - historyError d E m M ε := by
    rw [testLower,ht,independentMean,historyMean,Fintype.card_fin,historyError,sub_add_eq_sub_sub]
    rfl
  rw [hb,ht] at hc
  rw [marked_horizon hem]
  have hs0 := pow_nonneg (costScale_pos d hn).le k
  have hq := tail_pos he (Subset.refl _) M
  rcases le_total (independentMean d E g - historyError d E m M ε) 0 with hx|hx
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos _ hx)
    · exact mul_nonneg hs0 (marked_nonneg _ _ _ _ (fun σ z => (hf σ z).1))
    unfold historyFactor scaledTarget
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hs0)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx
  rw [historyFactor,scaledTarget,← mul_assoc _ _ (tailProb E E M),← hcost,historyPrice]
  have h' := Real.exp_le_exp.mpr (neg_le_neg (chargeAt_bound d k M (d*m/2)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le)
      (Real.exp_pos _).le) hq.le) hs0)
  exact le_of_eq (by ring)

end LateClique
