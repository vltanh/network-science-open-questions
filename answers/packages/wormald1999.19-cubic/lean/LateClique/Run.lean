module

public import LateClique.Partial

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d : ℕ} {U : Finset V} {G J : Graph V} {x y : V}

variable {f g : Graph V → ℝ} {t : ℕ}

lemma run_mono (h : ∀ J, f J ≤ g J) (d t : ℕ) (G : Graph V) :
    run d f t G ≤ run d g t G := by
  induction t generalizing G with
  | zero => exact h G
  | succ t ih =>
    rw [run,run]
    split
    · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _) (by positivity)
    exact ih G

lemma run_const (d t : ℕ) (c : ℝ) (G : Graph V) :
    run d (fun _ => c) t G = c := by
  induction t generalizing G with
  | zero => rfl
  | succ t ih =>
    rw [run]
    split
    · rename_i hG
      simp only [ih,sum_const,nsmul_eq_mul]
      have hpos : 0 < (#(options d univ G):ℝ) := by exact_mod_cast card_pos.mpr hG
      field_simp
    exact ih G

lemma run_sum {I : Type} (d t : ℕ) (f : I → Graph V → ℝ) (S : Finset I)
    (G : Graph V) : run d (fun J => ∑ i ∈ S, f i J) t G =
      ∑ i ∈ S, run d (f i) t G := by
  induction t generalizing G with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    split
    · simp only [ih,div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
    exact ih G

lemma run_scale (d t : ℕ) (c : ℝ) (f : Graph V → ℝ) (G : Graph V) :
    run d (fun J => c * f J) t G = c * run d f t G := by
  induction t generalizing G with
  | zero => rfl
  | succ t ih =>
    rw [run,run]
    split
    · simp only [ih, ← mul_sum, mul_div_assoc]
    exact ih G

lemma run_add (d t u : ℕ) (f : Graph V → ℝ) (G : Graph V) :
    run d f (t+u) G = run d (run d f u) t G := by
  induction t generalizing G with
  | zero => simp [run]
  | succ t ih =>
    rw [Nat.succ_add,run,run]
    simp only [ih]

lemma prob_bounds (d t : ℕ) (E : Graph V → Prop) (G : Graph V) :
    0 ≤ run d (indicator E) t G ∧ run d (indicator E) t G ≤ 1 := by
  constructor
  · simpa only [run_const] using run_mono
      (show ∀ J, 0 ≤ indicator E J by intro J; unfold indicator; split <;> simp) d t G
  · simpa only [run_const] using run_mono
      (show ∀ J, indicator E J ≤ 1 by intro J; unfold indicator; split <;> simp) d t G

lemma run_step_lower (E : Graph V → Prop) (t : ℕ) (S : Finset (V × V))
    (hs : S ⊆ options d univ G) (hn : S.Nonempty) (c : ℝ)
    (h : c * #(options d univ G) ≤ ∑ p ∈ S, run d (indicator E) t (link G p.1 p.2)) :
    c ≤ run d (indicator E) (t+1) G := by
  have hG := hn.mono hs
  rw [run,ite_eq_left hG,le_div_iff₀ (by exact_mod_cast card_pos.mpr hG)]
  exact h.trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (prob_bounds _ _ _ _).1))

lemma no_steps (ho : ¬(options d univ G).Nonempty) (f : Graph V → ℝ) (t : ℕ) :
    run d f t G = f G := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ite_eq_right ho,ih]

lemma terminal_of_deficit (f : Graph V → ℝ) (m t : ℕ) (hg : Valid d univ G)
    (hr : deficit d univ G < 2*(m+1)) :
    run d f (m+t) G = run d f m G := by
  induction m generalizing G with
  | zero =>
    have ho : ¬(options d univ G).Nonempty := by
      rintro ⟨⟨x,y⟩,he⟩
      have := deficit_link hg.simple he
      omega
    simp only [no_steps ho]
  | succ m ih =>
    by_cases ho : (options d univ G).Nonempty
    · rw [Nat.succ_add,run,run,ite_eq_left ho,ite_eq_left ho]
      congr 1
      refine sum_congr rfl ?_
      rintro ⟨x,y⟩ he
      apply ih (hg.link he)
      have := deficit_link hg.simple he
      omega
    rw [no_steps ho,no_steps ho]

/-- The deterministic edge bound suffices to run the process to termination. See `lem:terminal`. -/
theorem terminal (V : Type) [Fintype V] (d : ℕ) (f : Graph V → ℝ) (t : ℕ) :
    run d f (d * Fintype.card V / 2 + t) emptyGraph =
      run d f (d * Fintype.card V / 2) emptyGraph := by
  apply terminal_of_deficit f _ _ (empty_valid d _)
  rw [deficit_empty,card_univ]
  omega

/-- Cost of following a fixed sequence while at most m vertices are active. -/
def pathCost (m t : ℕ) : ℝ := (1/((m:ℝ)^2))^t

lemma pathCost_pos {m : ℕ} (hm : 0 < m) (t : ℕ) : 0 < pathCost m t := by
  unfold pathCost
  positivity

lemma follow_target (E : Graph V → Prop) (hg : Valid d U G) (hj : prepared d U J)
    (hsub : ∀ v w, G v w → J v w) (he : E J) {m : ℕ}
    (hm : 0 < m) (ha : #(active d univ G) ≤ m)
    (ht : deficit d U G = 2*t) :
    pathCost m t ≤ run d (indicator E) t G := by
  induction t generalizing G with
  | zero =>
    have h0 : prepared d U G := ⟨hg,by omega⟩
    rw [prepared_ext h0 hj hsub]
    simp [pathCost,run,indicator,he]
  | succ t ih =>
    obtain ⟨x,y,hxy,hj'⟩ := new_pair hg hj hsub (by omega)
    have hs : ∀ v w, G v w → link G x y v w := fun _ _ h => Or.inl h
    have h' := ih (hg.link hxy) hj'
      ((card_le_card (active_le hs)).trans ha) (by have := deficit_link hg.simple hxy; omega)
    apply run_step_lower E t {(x,y)}
      (singleton_subset_iff.mpr (options_mono (subset_univ _) hxy)) (singleton_nonempty _) _
    rw [sum_singleton]
    apply le_trans _ h'
    have hu : (#(options d univ G) : ℝ) ≤ (m:ℝ)^2 := by
      exact_mod_cast (card_options_upper d univ G).trans (Nat.pow_le_pow_left ha 2)
    apply (mul_le_mul_of_nonneg_left hu (pathCost_pos hm (t+1)).le).trans_eq
    unfold pathCost
    rw [pow_succ,mul_assoc,one_div,inv_mul_cancel₀ (by positivity),mul_one]

end LateClique
