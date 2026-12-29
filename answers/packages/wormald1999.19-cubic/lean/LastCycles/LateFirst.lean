module

public import LastCycles.Prefix

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

open Filter Topology

variable {n d l r t i I y S : ℕ}

lemma final_thaw (hd : 1 ≤ d) (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2)
    (hy : 40*(I:ℝ) < n * poisson d y)
    (l r : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (hs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a+b)^r ≤ c * (a^r+b^r)) :
    finalMoment d l r n ≤
      c * (traced d I (fun G _ => cycles l G ^ r) t emptyGraph (blank (Fin n) y) 0 +
        priceRisk d l r I) := by
  have s := starting_stage (Fin n) hd hI (t:=t) (by simpa only [Fintype.card_fin] using ht)
  have hr := run_thaw s hI le_rfl (y:=y) (by simpa only [Fintype.card_fin] using hy)
    (blank (Fin n) y) l r c hc hs
  have hb := risk_initial (Fin n) hd hI l r
  rw [Fintype.card_fin] at hb
  rw [Nat.add_comm I t,ht] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (zero_le_one.trans hc))

lemma bound_eventual (hd : 1 ≤ d) (hl : 3 ≤ l) (r : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, finalMoment d l r n ≤ C := by
  let I := 100*d^2
  refine ⟨2^r * ((crowd d l r + 2^r * packPrice d l r) + priceRisk d l r I),?_⟩
  filter_upwards [good_parameters hd (show 0 < l by omega) (I:=I)
    (by unfold I; positivity) 0] with n hh
  obtain ⟨hn,y,t,ht,hy,he,hs⟩ := hh
  refine (final_thaw hd le_rfl ht hy l r (2^r) (one_le_pow₀ (by norm_num))
    (fun _ _ => power_split r)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (traced_cycles hd hl le_rfl ht hn he hs r)
    le_rfl) (by positivity)

lemma bound_all {f : ℕ → ℝ} (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, f n ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, f n ≤ C := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  let B := ∑ i ∈ range N, |f i|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+|C|+B,by positivity,fun n => ?_⟩
  rcases lt_or_ge n N with h|h
  · have he : |f n| ≤ B := single_le_sum (f:=fun i => |f i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr h)
    exact (le_abs_self _).trans (he.trans (le_add_of_nonneg_left (by positivity)))
  exact (hN n h).trans ((le_abs_self _).trans (by linarith))

/-- Uniformly bounded moments of all fixed orders for each fixed cycle length. See `thm:bounded`. -/
theorem boundedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, finalMoment d l r n ≤ C := by
  exact bound_all (bound_eventual (by omega : 1 ≤ d) hl r)

lemma late_deterministic (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2)
    (hn : 0 < n) (hy : 40*(I:ℝ) < n * poisson d y)
    (he : n * poisson d ((y:ℝ)+1) ≤ 40*(I:ℝ)) (hs : fitsScale l I y S) :
    finalMoment d l 1 n - earlyMoment d l 1 n S ≤
      packPrice d l 1 * powerTail (l-1) S + priceRisk d l 1 I := by
  have hh := final_thaw hd hI ht hy l 1 1 le_rfl (by simp)
  have ht' := traced_late hd hl hI ht hn he hs
  have s := starting_stage (Fin n) hd hI (t:=t) (by simpa only [Fintype.card_fin] using ht)
  have hp := prior_prefix s hI (marked_empty _ y) hs.1 le_rfl l
  rw [Nat.add_comm I t,ht] at hp
  simp only [earlyMoment,pow_one,one_mul] at hh ⊢
  linarith

/-- Upper bound on the mean number of terminal cycles after fixed discrete exposure. See `thm:late`. -/
theorem lateMean (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ finalMoment d l 1 n - earlyMoment d l 1 n S ∧
        finalMoment d l 1 n - earlyMoment d l 1 n S ≤ C / (1+(S:ℝ))^(l-1) := by
  refine ⟨packPrice d l 1+1,add_pos_of_nonneg_of_pos (packPrice_nonneg _ _ _) zero_lt_one,
    fun S => ?_⟩
  have h₀ := (priceRisk_zero d l 1).eventually (ge_mem_nhds (powerTail_pos (l-1) S))
  obtain ⟨I,hr,hI⟩ := (h₀.and (eventually_ge_atTop (100*d^2))).exists
  have hd' : 1 ≤ d := by omega
  filter_upwards [good_parameters hd' (show 0 < l by omega)
    (lt_of_lt_of_le (by positivity) hI) S] with n hh
  obtain ⟨hn,y,t,ht,hy,he,hs⟩ := hh
  refine ⟨sub_nonneg.mpr (early_le _ _ _ _ _),
    (late_deterministic hd' hl hI ht hn hy he hs).trans ?_⟩
  refine (add_le_add le_rfl hr).trans ?_
  rw [powerTail]
  exact le_of_eq (by ring)

end LastCycles
