module

public import LastCycles.Intensities

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r t I y j : ℕ} {x h S : ℝ}
open Filter Topology

def safety (l n : ℕ) := (l+1) * cutoffIndex n

lemma safety_window (l : ℕ) : Window (safety l) := by
  refine ⟨tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (cutoffIndex n)
    (Nat.succ_pos l)) cutoff_large,?_⟩
  simpa only [safety,Nat.cast_mul,mul_div_assoc,mul_zero] using
    cutoff_window.small.const_mul ((l+1:ℕ):ℝ)

lemma safety_bounds (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, (l:ℝ)*log (log n) ≤ safety l n ∧
      1 + (safety l n:ℝ) ≤ (l+2:ℝ) * log (log n) := by
  filter_upwards [(Real.tendsto_log_atTop.comp log_nat_large).eventually_ge_atTop
    ((l:ℝ)+1)] with n hn
  simp only [Function.comp_apply] at hn
  have hp : 1 ≤ log (log n) := by linarith
  have hh := Nat.floor_le (zero_le_one.trans hp)
  have h' := Nat.lt_floor_add_one (log (log n))
  simp only [safety,cutoffIndex,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> nlinarith

lemma crossing_floor (hd : 1 ≤ d) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      40 * (safety l n:ℝ) < n * poisson d ⌊log n/2⌋₊ := by
  let h := safety_window l
  have hs := h.arrival hd (-24)
  have hh := h.center_ratio d (-24)
  filter_upwards [hs.eventually (lt_mem_nhds (show 20 < exp (-(-24)) by
      linarith [Real.add_one_le_exp (-(-24))])),
    hh.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    h.real.eventually_gt_atTop 0,log_nat_large.eventually_gt_atTop 0] with n ha hb hi hn
  rw [normalized,lt_div_iff₀ (by positivity)] at ha
  rw [lt_div_iff₀ hn] at hb
  have ht := Nat.floor_le (show 0 ≤ log n / 2 by positivity)
  refine lt_of_lt_of_le (show 40*(safety l n:ℝ) < n *
    poisson d (center d n (safety l n)+(-24)) by linarith) ?_
  exact mul_le_mul_of_nonneg_left (poisson_antitone _ (by positivity) (by linarith))
    (by positivity)

lemma center_upper (hd : 1 ≤ d) (hi : 1 ≤ I) (hn : 0 < n)
    (hl : 0 < log n) (hu : 0 ≤ log (log n)) :
    center d n I ≤ log n + d * log (log n) := by
  have hp : (1:ℝ) ≤ ((2*(d-1).factorial*I:ℕ):ℝ) := by
    exact_mod_cast (show 0 < 2*(d-1).factorial*I by positivity)
  rw [center,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  rw [Nat.cast_sub hd,Nat.cast_one]
  linarith [Real.log_nonneg hp]

lemma barrier_upper (hd : 1 ≤ d) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 40*(safety l n:ℝ) < n * poisson d y →
      (y:ℝ) ≤ log n + d * log (log n) := by
  let h := safety_window l
  have ht := h.arrival hd 0
  rw [neg_zero,Real.exp_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 20)),
    h.large.eventually_ge_atTop 1,(h.center_large d 0).eventually_ge_atTop 0,
    log_nat_large.eventually_gt_atTop 1,eventually_gt_atTop (0:ℕ)] with n ha hi hb hl hn
  intro y hy
  have hc := center_upper hd hi hn (zero_lt_one.trans hl) (Real.log_nonneg hl.le)
  rw [normalized,div_lt_iff₀ (by positivity)] at ha
  refine le_trans (b:=center d n (safety l n)) (le_of_not_gt fun h' => ?_) hc
  have hh := mul_le_mul_of_nonneg_left (poisson_antitone d hb (show
    center d n (safety l n) + 0 ≤ y by linarith)) (Nat.cast_nonneg n (α:=ℝ))
  linarith

end LastCycles
