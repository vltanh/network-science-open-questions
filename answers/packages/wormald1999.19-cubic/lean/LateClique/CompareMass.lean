module

public import LateClique.PrefixMean

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}


variable {δ : ℝ}

/-- Additive variation of the active count controls the likelihood ratio of fresh pairs. -/
lemma compare_denominator {A B F b' d' : ℝ} (hb : 0 ≤ b') (ha : 2*b' ≤ A)
    (hba : B ≤ A+2*b') (hB : 0 ≤ B) (hF : A^2 ≤ F + A*d') (hf : 0 ≤ F)
    (hδ : 0 < δ) (hl : (1+δ)*d' + 6*b' ≤ δ*A) : B^2 ≤ exp δ * F := by
  have h : 0 ≤ A := by linarith
  refine le_trans (pow_le_pow_left₀ hB hba 2) (le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) hf))
  nlinarith [mul_le_mul_of_nonneg_left hl h,
    mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1+δ)]

def slack (d b W : ℕ) (δ : ℝ) :=
  100*d^2 ≤ W ∧ 2*b ≤ W ∧ (1+δ)*d + 6*b ≤ δ*W

lemma slack_exists (d b : ℕ) (hδ : 0 < δ) : ∃ W, slack d b W δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (((1+δ)*d + 6*b)/δ)
  refine ⟨100*d^2+2*b+m,by omega,by omega,?_⟩
  rw [div_lt_iff₀ hδ] at hm
  push_cast
  nlinarith [show (0:ℝ) ≤ 100*(d:ℝ)^2+2*b by positivity]

lemma compare_factor (h : validPrefix d ω i) (hi : i ≤ L)
    (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hw : slack d b W δ) (hL : 2*L+2*d*W ≤ d*n) :
    (n:ℝ)^2 / #(options d univ (pastGraph ω i)) ≤
      exp δ * (blockFactor d b ω (2*i))^2 := by
  let A := #(available d ω (2*i))
  let B := #(available d ω (start b (2*i)))
  let F := #(options d univ (pastGraph ω i))
  have ha : W ≤ A := by
    have h₁ : d*n ≤ 2*i+d*A := available_bound d ω (by omega)
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [show 2*d*W=d*W+d*W by ring] at hL
    omega
  have hb₁ : A ≤ B := card_le_card (available_mono _ _ (start_le _ _))
  have hb₂ : B ≤ A+2*b := by
    have h₁ := available_progress d ω (start_le b (2*i)) (by omega)
    have h₂ := start_gap hb (2*i)
    unfold B A
    omega
  have hf : A^2 ≤ F + A*d := by
    have h₁ := card_options_lower d univ (pastGraph ω i)
    rw [h.active_eq hi] at h₁
    exact h₁
  have hh : (B:ℝ)^2 ≤ exp δ * F := by
    refine compare_denominator (b':=b) (d':=d) (A:=A) (by positivity) ?_ ?_
      (by positivity) ?_ (by positivity) hδ (hw.2.2.trans ?_)
    · exact_mod_cast hw.2.1.trans ha
    · exact_mod_cast hb₂
    · exact_mod_cast hf
    gcongr
  have hB : 0 < (B:ℝ) := by
    exact_mod_cast (show 0 < 2*b by omega).trans_le (hw.2.1.trans (ha.trans hb₁))
  have hs : Stage d (deficit d univ (pastGraph ω i)/2) (pastGraph ω i) := by
    obtain ⟨hv,he,-⟩ := h.structure hi
    have hh₁ := hw.1
    have hh₂ : W ≤ d*W := Nat.le_mul_of_pos_left _ hd
    rw [show 2*d*W=d*W+d*W by ring] at hL
    exact ⟨hd,by omega,hv,rfl⟩
  have hF : 0 < (F:ℝ) := hs.card_pos
  change (n:ℝ)^2/F ≤ exp δ*(n/B)^2
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ hF (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))]

lemma blockMass_pair (a : Fin L) (hc : withinCap d ω (2*(a.val+1))) (b : ℕ) :
    blockMass d b ω (2*(a.val+1)) = blockMass d b ω (2*a.val) *
      (blockFactor d b ω (2*a.val))^2 := by
  rw [show 2*(a.val+1)=2*a.val+1+1 by omega] at hc ⊢
  obtain ⟨hc₁,h₂⟩ := (cap_succ (pos_right a) ω d).mp hc
  have h₁ := ((cap_succ (pos_left a) ω d).mp hc₁).2
  rw [blockMass_succ _ _ _ (pos_right a),blockMass_succ _ _ _ (pos_left a),
    ite_eq_left h₁,ite_eq_left h₂,mul_assoc,sq]
  have he : start b (2*a.val+1) = start b (2*a.val) := by
    unfold start
    rw [show (2*a.val+1)/2 = 2*a.val/2 by omega]
  simp only [blockFactor,he]

lemma compare_mass (ω : Drawing n L) (hi : i ≤ L)
    (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hw : slack d b W δ) (hL : 2*L+2*d*W ≤ d*n) :
    edgeMass d ω i ≤ exp (δ*i) * blockMass d b ω (2*i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let a : Fin L := ⟨i,hi⟩
    by_cases h : validPrefix d ω (a.val+1)
    · obtain ⟨hv,he⟩ := (validPrefix_succ d ω a).mp h
      have hc := h.cap hi
      change edgeMass d ω (a.val+1) ≤ exp (δ*((a.val+1:ℕ):ℝ)) *
        blockMass d b ω (2*(a.val+1))
      rw [edgeMass_succ,ite_eq_left he,blockMass_pair a hc]
      have hh := compare_factor hv a.isLt.le hd hb hδ hw hL
      refine (mul_le_mul (ih a.isLt.le) hh (by positivity)
        (mul_nonneg (Real.exp_pos _).le (blockMass_nonneg _ _ _ _))).trans ?_
      push_cast
      rw [mul_add,mul_one,Real.exp_add]
      change exp (δ*a.val) * blockMass d b ω (2*a.val) * _ ≤ _
      exact le_of_eq (by ring)
    rw [edgeMass,ite_eq_right h]
    exact mul_nonneg (Real.exp_pos _).le (blockMass_nonneg _ _ _ _)

lemma compare_cut (hn : 0 < n) (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hw : slack d b W δ) (hL : 2*L+2*d*W ≤ d*n) (η : ℝ) :
    process (V:=Fin n) d (emptyCut η) ≤
      exp (δ*L) * blockMean d b (2*L) (fun ω : Drawing n L =>
        indicator (emptyCut η) (pastGraph ω L)) := by
  have h₁ : 2*L+200*d^2 ≤ d*n := by
    have hh₁ := hw.1
    have hh₂ : W ≤ d*W := Nat.le_mul_of_pos_left _ hd
    rw [show 2*d*W=d*W+d*W by ring] at hL
    omega
  refine (emptyCut_bound (L:=L) (by omega) η).trans ?_
  rw [← prefixMean hn hd h₁ le_rfl,blockMean,← mean_scale]
  apply mean_mono
  intro ω
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (compare_mass ω le_rfl hd hb hδ hw hL)
    (by unfold indicator; split <;> norm_num)

end LateClique
