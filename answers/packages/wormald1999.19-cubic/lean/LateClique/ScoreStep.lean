module

public import LateClique.ScoreBounds

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

def plenty (n L d b J : ℕ) (ρ : ℝ) :=
  ∀ (ω : Drawing n L) t, t < J → (n:ℝ) ≤ ρ * #(available d ω (start b t))

lemma sum_red (hd : 2 ≤ d) (hn : 0 < n) (hp : position p = t)
    (hρ : 0 ≤ ρ) (hA : plenty n L d b J ρ) (ht : t < J)
    (hz : 0 < z) (hu : z ≤ 1) (χ : Pattern L) (r : ℕ) (ω : Drawing n L) :
    ∑ x ∈ available d ω t, score χ r (t+1) z (Function.update ω p x) ≤
      (#(available d ω (start b t)):ℝ) * score χ r t (z+(ρ/n)*(1-z)) ω := by
  refine (sum_le_sum (fun x _ => score_red hz hu hp χ r ω x)).trans ?_
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr (witness_active hd _ _ _ _),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (card_le_card (available_mono d ω (start_le b t))))
    (score_nonneg hz.le χ r t ω)
  refine (add_le_add_left hm _).trans ?_
  unfold score
  split
  · exact red_power (by positivity) (by positivity) hρ (hA ω t ht) hz hu _
  simp

lemma sum_blue (hd : 2 ≤ d) (hn : 0 < n) (hp : position p = t)
    (hχ : χ p = false) (hz : 0 ≤ z) (hu : z ≤ 1) (r b : ℕ) (ω : Drawing n L) :
    ∑ x ∈ available d ω t, score χ r (t+1) z (Function.update ω p x) ≤
      (#(available d ω (start b t)):ℝ) * score χ r t (z*(1-1/n)) ω := by
  refine (sum_le_sum (fun x _ => score_blue hz hu hp hχ r ω x)).trans ?_
  rw [sum_sub_distrib,sum_ite_mem,inter_eq_right.mpr (witness_active hd _ _ _ _),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (card_le_card (available_mono d ω (start_le b t))))
    (score_nonneg hz χ r t ω)
  refine (sub_le_sub hm le_rfl).trans ?_
  unfold score
  split
  · refine blue_power (by positivity) (by exact_mod_cast hn) ?_ hz _
    exact_mod_cast (show #(available d ω (start b t)) ≤ n by
      simpa using card_le_univ (available d ω (start b t)))
  simp

lemma sum_blue_early (d b : ℕ) (hp : position p = t) (hχ : χ p = false)
    (hz : 0 ≤ z) (hu : z ≤ 1) (r : ℕ) (ω : Drawing n L) :
    ∑ x ∈ available d ω t, score χ r (t+1) z (Function.update ω p x) ≤
      (#(available d ω (start b t)):ℝ) * score χ r t z ω := by
  have hh (x : Fin n) (_ : x ∈ available d ω t) :
      score χ r (t+1) z (Function.update ω p x) ≤ score χ r t z ω := by
    refine (score_blue hz hu hp hχ _ _ _).trans (sub_le_self _ ?_)
    split
    · exact score_nonneg hz _ _ _ _
    exact le_rfl
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (card_le_card (available_mono d ω (start_le b t))))
    (score_nonneg hz χ r t ω)

lemma sum_red_early (hp : position p = t) (hr : t < r) (hχ : χ p = true)
    (hρ : 0 < ρ) (hA : plenty n L d b J ρ) (hrJ : r ≤ J)
    (hsmall : 4*(r:ℝ)*ρ ≤ z*n) (hz : 0 < z) (hu : z ≤ 1) (ω : Drawing n L) :
    ∑ x ∈ available d ω t, score χ r (t+1) z (Function.update ω p x) ≤
      (#(available d ω (start b t)):ℝ) * ((1+z)/2 * score χ r t z ω) := by
  refine (sum_le_sum (fun x _ => score_early hz hu hp hr hχ ω x)).trans ?_
  rw [sum_add_distrib,sum_ite_mem,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (card_le_card (available_mono d ω (start_le b t))))
    (mul_nonneg (score_nonneg hz.le χ r t ω) hz.le)
  refine (add_le_add_left hm _).trans (early_power (by positivity)
    (score_nonneg hz.le χ r t ω) hz hu ?_)
  have ht : #(available d ω t ∩ touched ω t) ≤ r :=
    (card_le_card inter_subset_right).trans ((touched_bound _ (hp ▸ (pos_lt p).le)).trans hr.le)
  have h₁ := mul_le_mul_of_nonneg_left (hA ω t (hr.trans_le hrJ)) hz.le
  apply le_of_mul_le_mul_right _ hρ
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr ht) (by norm_num : (0:ℝ) ≤ 4))
    hρ.le).trans (hsmall.trans ?_)
  simpa [mul_comm,mul_left_comm,mul_assoc] using h₁

lemma blockMean_scale (d b t : ℕ) (C : ℝ) (f : Drawing n L → ℝ) :
    blockMean d b t (fun ω => C * f ω) = C * blockMean d b t f := by
  simp only [blockMean,← mean_scale,mul_left_comm C]

lemma initial_score (hn : 0 < n) (hρ : 0 < ρ) (hA : plenty n L d b J ρ) (hrJ : r ≤ J)
    (hsmall : 4*(r:ℝ)*ρ ≤ z*n) (hz : 0 < z) (hu : z ≤ 1) (χ : Pattern L)
    (ht : t ≤ r) (hL : r ≤ 2*L) :
    blockMean d b t (score (n:=n) χ r t z) ≤ ((1+z)/2)^tally χ t true := by
  induction t with
  | zero =>
    let : NeZero n := ⟨hn.ne'⟩
    simp [blockMean,mean_const,score,witnesses]
  | succ t ih =>
    obtain ⟨p,hp⟩ := pos_exists (ht.trans hL)
    rw [tally_succ _ hp]
    cases hc : χ p
    · simp only [Bool.false_eq_true,ite_false,add_zero]
      exact (blockMean_step hn hp _ _ (score_nonneg hz.le _ _ _) (fun ω _ =>
        sum_blue_early d b hp hc hz.le hu _ ω)).trans (ih (by omega))
    rw [ite_eq_left rfl,pow_succ']
    refine le_trans (blockMean_step hn hp _ (fun ω => (1+z)/2 * score χ r t z ω)
      (fun ω => mul_nonneg (by positivity) (score_nonneg hz.le _ _ _ _))
      (fun ω _ => sum_red_early hp ht hc hρ hA hrJ hsmall hz hu ω)) ?_
    rw [blockMean_scale]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)

end LateClique
