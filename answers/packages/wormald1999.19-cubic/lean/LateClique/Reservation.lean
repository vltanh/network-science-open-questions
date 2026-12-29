module

public import LateClique.Attenuation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k t i : ℕ} {U : Finset V} {G : Graph V} {B : ℝ}


/-- Deficit measured in edges at the transition to deterministic completion. -/
def stopDeficit (d : ℕ) := 2*(d+1)^3

lemma stopDeficit_large (d : ℕ) : d^2 < stopDeficit d := by
  unfold stopDeficit
  nlinarith [Nat.zero_le (d^3)]

lemma adjusted_gain (hB : 1 ≤ B) (hd : 1 ≤ d) (hu : #Uᶜ = k)
    (hg : Valid d U G) (hi : stopDeficit d ≤ i) (hr : deficit d U G = 2*(i+1)) :
    (options d U G).Nonempty ∧
    attenuation d k B ((i:ℝ)+1) * #(options d univ G) ≤
      attenuation d k B i * ∑ p ∈ options d U G,
        (potential B d U G / potential B d U (link G p.1 p.2))^k := by
  have hi' : d^2 < i := lt_of_lt_of_le (stopDeficit_large d) hi
  have hi0 : 0 < i := by omega
  obtain ⟨ha',ha⟩ := active_bounds d U G
  rw [hr] at ha ha'
  have hf := card_options_lower d U G
  have ht := hg.count_all hd
  rw [hu] at ht
  have hd0 : 0 < (d : ℝ) := by positivity
  have hi2 : (d:ℝ)^2 ≤ (i:ℝ)+1 := by exact_mod_cast (show d^2 ≤ i+1 by omega)
  have ha0 : 2*((i:ℝ)+1) ≤ d * (#(active d U G):ℝ) := by exact_mod_cast ha
  have hf0 : (#(active d U G):ℝ)^2 ≤ #(options d U G) + (#(active d U G):ℝ)*d := by
    exact_mod_cast hf
  obtain ⟨_,hF⟩ := quadratic_options hd0 hi2 ha0 hf0
  constructor
  · have hFp : 0 < (d:ℝ)^2 * #(options d U G) := lt_of_lt_of_le (by positivity) hF
    have hFo := pos_of_mul_pos_right hFp (by positivity)
    exact card_pos.mp (by exact_mod_cast hFo)
  · have hl := potential_gain hB hg.simple (by omega : 2 < deficit d U G) k
    have h := corrected_gain hd0 (Nat.cast_nonneg k) hB hi2 ha0 (by exact_mod_cast ha')
      hf0 (T := #(options d univ G)) (by exact_mod_cast ht) (by exact_mod_cast
        (show 1 < i+1 by omega)) hl
    simpa using h

lemma initial_reservation (hB : 1 ≤ B) (hd : 1 ≤ d) (hu : #Uᶜ = k)
    (hg : Valid d U G) (hr : deficit d U G = 2 * stopDeficit d) :
    pathCost (2*stopDeficit d+k) (stopDeficit d) * attenuation d k B (stopDeficit d) /
       (potential B d U G)^k ≤ run d (indicator (prepared d U)) (stopDeficit d) G := by
  have hc : 0 < stopDeficit d := by unfold stopDeficit; positivity
  have hm : 0 < 2 * stopDeficit d + k := by omega
  have he : Even (deficit d U G) := by rw [hr]; exact even_two_mul _
  obtain ⟨J,hj,hsub⟩ := completion V d U G hd hg he (by rw [hr]; unfold stopDeficit; omega)
  have ha := complement_active hg hd
  rw [hr,hu] at ha
  apply le_trans _ (follow_target _ hg hj hsub hj hm ha hr)
  have hL := potential_one hB (show 0 < deficit d U G by omega)
  have hM := attenuation_le (Nat.cast_nonneg d) (Nat.cast_nonneg k) hB
    (by exact_mod_cast hc : 1 ≤ (stopDeficit d:ℝ))
  rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hL) k)]
  exact mul_le_mul_of_nonneg_left (hM.trans (one_le_pow₀ hL)) (pathCost_pos hm _).le

theorem reserve_run (hB : 1 ≤ B) (hd : 1 ≤ d) (hu : #Uᶜ = k)
    (hg : Valid d U G) (hi : stopDeficit d ≤ i) (hr : deficit d U G = 2*i) :
    pathCost (2*stopDeficit d+k) (stopDeficit d) * attenuation d k B i /
       (potential B d U G)^k ≤ run d (indicator (prepared d U)) i G := by
  induction i, hi using Nat.le_induction generalizing G with
  | base => exact initial_reservation hB hd hu hg hr
  | succ i hi ih =>
    obtain ⟨hn,hstep⟩ := adjusted_gain hB hd hu hg hi hr
    apply run_step_lower _ i (options d U G) (options_mono (subset_univ U)) hn
    let c := pathCost (2*stopDeficit d+k) (stopDeficit d)
    let L := potential B d U G
    have hc : 0 < c := pathCost_pos (by unfold stopDeficit; positivity) _
    have hl : 0 < L := lt_of_lt_of_le zero_lt_one
      (potential_one hB (show 0 < deficit d U G by omega))
    have h := mul_le_mul_of_nonneg_left hstep (show 0 ≤ c / L^k by positivity)
    rw [← mul_assoc, ← mul_assoc, mul_sum] at h
    push_cast
    refine le_trans (le_trans (le_of_eq ?_) h) (sum_le_sum ?_)
    · unfold c L
      ring
    · rintro ⟨x,y⟩ hp
      have hr' : deficit d U (link G x y) = 2*i := by
        have := deficit_link hg.simple hp
        omega
      apply le_trans _ (ih (hg.link hp) hr')
      change c / L^k * _ * (L / potential B d U (link G x y))^k ≤ _
      change _ ≤ c * _ / _
      rw [div_pow]
      exact le_of_eq (by field_simp)

lemma log_one {n : ℕ} (hn : ⌈exp 1⌉₊ ≤ n) : 1 ≤ log n := by
  have h : exp 1 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h)).mpr h

lemma price_upper {n : ℕ} {S : Finset (Fin n)} (hd : 1 ≤ d) (hi : 1 ≤ i)
    (hn : 1 ≤ log n) (hib : i ≤ n^2) :
    potential (1+log i) d S emptyGraph ≤
      3^(d-1) * ((n:ℝ)*(log n)^(d-1)) := by
  have hlog : log i ≤ 2 * log n := by
    have hl := Real.log_le_log (by positivity : 0 < (i:ℝ))
      (by exact_mod_cast hib : (i:ℝ) ≤ (n:ℝ)^2)
    rw [Real.log_pow] at hl
    simpa using hl
  have hnon : 0 ≤ log i := Real.log_nonneg (by exact_mod_cast hi)
  rw [potential_empty _ hd]
  calc
    _ ≤ (n:ℝ) * (3 * log n)^(d-1) := by
      have : 0 ≤ log n := by linarith
      gcongr
      · simpa using card_le_univ S
      · linarith
    _ = _ := by rw [mul_pow]; ring

/-- Probability of saturating an exterior set while leaving a fixed set untouched. See `lem:reservation`. -/
theorem reservation (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset (Fin n), #Uᶜ = k →
      Even (d * #U) →
      c ≤ run d (indicator (prepared d U)) (d * #U / 2) emptyGraph *
        ((n:ℝ) * (Real.log n)^(d-1))^k := by
  let c := pathCost (2*stopDeficit d+k) (stopDeficit d)
  have hc : 0 < c := pathCost_pos (by unfold stopDeficit; positivity) _
  refine ⟨c * exp (-2*penalty d k) / (3^(d-1))^k,by positivity,
    max ⌈exp 1⌉₊ (d + 2*stopDeficit d+k),?_⟩
  intro n hn U hu he
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  let i := d * #U / 2
  have hcard := card_add_card_compl U
  rw [hu,Fintype.card_fin] at hcard
  have hi : 2*i = d * #U := Nat.mul_div_cancel' he.two_dvd
  have hti : stopDeficit d ≤ i := by
    have : #U ≤ d*#U := by simpa using Nat.mul_le_mul_right #U hd
    omega
  have hi1 : 1 ≤ i := by have := stopDeficit_large d; omega
  have hib : i ≤ n^2 := by
    have h : d * #U ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]
    omega
  have hlog := log_one hn'
  have hlog' : 0 ≤ log i := Real.log_nonneg (by exact_mod_cast hi1)
  let B := 1 + log i
  have hB : 1 ≤ B := by unfold B; linarith
  have hr : deficit d U emptyGraph = 2*i := by simp [deficit,hi,mul_comm]
  have hrun := reserve_run (k := k) hB hd (by convert! hu using 1; congr!) (empty_valid d U) hti hr
  have hp : 0 < potential B d U emptyGraph := lt_of_lt_of_le zero_lt_one
    (potential_one hB (show 0 < deficit d U emptyGraph by omega))
  have hM := attenuation_ge (Nat.cast_nonneg d) (Nat.cast_nonneg k) hB
    (by exact_mod_cast hi1 : 1 ≤ (i:ℝ)) (by unfold B; linarith)
  rw [div_le_iff₀ (pow_pos hp _)] at hrun
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left hM hc.le) (hrun.trans ?_)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (price_upper (S := U) hd hi1 hlog hib) k)
    (prob_bounds _ _ _ _).1)
  rw [mul_pow]
  exact le_of_eq (by unfold i; ring)

end LateClique
