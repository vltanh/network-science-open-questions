module

public import LateClique.ExactStage

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k i I j t : ℕ} {G : Graph V} {x y : ℝ}

def drift (I i : ℕ) : ℝ := 5/4 * log ((i:ℝ)/I)

def earlyCost {V : Type} (k I i : ℕ) (_ : Graph V) (x : ℝ) : ℝ :=
  if drift I i < x then exp (2*k*(x-drift I i)) else 0

def loss (d k I i : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  1 + ∑ j ∈ Icc I i, track d (earlyCost k I j) (i-j) G x

def delay (d k I i : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  log (loss d k I i G x) / (2*k)

lemma track_nonneg (d t : ℕ) (G : Graph V) (x : ℝ)
    {f : Graph V → ℝ → ℝ} (h : ∀ G x, 0 ≤ f G x) : 0 ≤ track d f t G x := by
  simpa only [track_const] using track_mono d t G x h

omit [Fintype V] in
lemma earlyCost_nonneg (k I i : ℕ) (G : Graph V) (x : ℝ) : 0 ≤ earlyCost k I i G x := by
  unfold earlyCost
  split <;> positivity

lemma one_loss (d k I i : ℕ) (G : Graph V) (x : ℝ) : 1 ≤ loss d k I i G x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => track_nonneg _ _ _ _ (earlyCost_nonneg _ _ _))

lemma loss_pos (d k I i : ℕ) (G : Graph V) (x : ℝ) : 0 < loss d k I i G x :=
  zero_lt_one.trans_le (one_loss d k I i G x)

lemma delay_nonneg (d k I i : ℕ) (G : Graph V) (x : ℝ) : 0 ≤ delay d k I i G x :=
  div_nonneg (Real.log_nonneg (one_loss _ _ _ _ G x)) (by positivity)

lemma delay_left (k : ℕ) (hk : 1 ≤ k) (hi : I ≤ i) (d : ℕ) (G : Graph V) (x : ℝ) :
    x - delay d k I i G x ≤ drift I i := by
  by_cases h : drift I i < x
  · have ht : exp (2*k*(x-drift I i)) ≤ loss d k I i G x := by
      have hh := single_le_sum
        (f := fun j => track d (earlyCost k I j) (i-j) G x)
        (fun _ _ => track_nonneg _ _ _ _ (earlyCost_nonneg _ _ _))
        (mem_Icc.mpr ⟨hi,le_rfl⟩)
      rw [Nat.sub_self,track,earlyCost,ite_eq_left h] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
    have hl := Real.log_le_log (Real.exp_pos _) ht
    rw [Real.log_exp] at hl
    rw [sub_le_comm,delay,le_div_iff₀ (by positivity)]
    linarith
  linarith [delay_nonneg d k I i G x]

lemma loss_step (s : Stage d (i+1) G) (hi : I ≤ i) (k : ℕ) (x : ℝ) :
    (∑ p ∈ options d univ G, loss d k I i (link G p.1 p.2) (x-stepSize d G)) ≤
      #(options d univ G) * loss d k I (i+1) G x := by
  unfold loss
  rw [sum_Icc_succ_top (hi.trans (Nat.le_succ i)),sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_comm,mul_add,mul_add,mul_sum]
  have hz : 0 ≤ (#(options d univ G):ℝ) *
      track d (earlyCost k I (i+1)) (i+1-(i+1)) G x :=
    mul_nonneg s.card_pos.le (track_nonneg _ _ _ _ (earlyCost_nonneg _ _ _))
  apply add_le_add le_rfl
  refine le_trans ?_ (le_add_of_nonneg_right hz)
  apply sum_le_sum
  intro j hj
  have hle := (mem_Icc.mp hj).2
  rw [show i+1-j=i-j+1 by omega,track,ite_eq_left s.live,mul_div_cancel₀ _ s.card_pos.ne']

lemma loss_track (s : Stage d (j+t) G) (hj : 100*d^2 ≤ j)
    (hi : I ≤ j) (k : ℕ) (x : ℝ) :
    track d (loss d k I j) t G x ≤ loss d k I (j+t) G x := by
  induction t generalizing G x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [track,ite_eq_left s.live,div_le_iff₀ s.card_pos,mul_comm]
    refine le_trans ?_ (loss_step (i:=j+t) s (hi.trans (Nat.le_add_right _ _)) k x)
    exact sum_le_sum fun p hp => ih (s.next (hj.trans (Nat.le_add_right _ _)) hp) _

lemma exp_tangent (x y : ℝ) : exp x * (y-x+1) ≤ exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rwa [← Real.exp_add,add_sub_cancel] at h

lemma exp_segment {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : ℝ) :
    exp (t*x) ≤ (1-t) + t * exp x := by
  have ha := mul_le_mul_of_nonneg_left (exp_tangent (t*x) 0) (sub_nonneg.mpr h1)
  have hb := mul_le_mul_of_nonneg_left (exp_tangent (t*x) x) h0
  rw [Real.exp_zero] at ha
  nlinarith

lemma exp_mean {A : Type} (T : Finset A) (f : A → ℝ) {w t : ℝ} (hw : 0 < w)
    (hf : ∀ p, 0 < f p) (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : ∑ p ∈ T, f p ≤ #T * w) :
    ∑ p ∈ T, exp (t * log (f p)) ≤ #T * exp (t * log w) := by
  have hb (p) : exp (t * log (f p)) ≤ exp (t * log w) * ((1-t)+t * (f p/w)) := by
    have he := exp_segment h0 h1 (log (f p/w))
    rw [Real.exp_log (div_pos (hf p) hw),Real.log_div (hf p).ne' hw.ne'] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [← Real.exp_add,show t*log w + t*(log (f p)-log w) = t*log (f p) by ring]
  refine le_trans (sum_le_sum fun p _ => hb p) ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm (#T:ℝ) (exp (t*log w))]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  have he := (div_le_iff₀ hw).mpr h
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left he h0]

lemma delay_step (s : Stage d (i+1) G) (hi : I ≤ i) (hk : 1 ≤ k)
    (x : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ k) :
    ∑ p ∈ options d univ G,
      exp (a * delay d k I i (link G p.1 p.2) (x-stepSize d G)) ≤
      #(options d univ G) * exp (a * delay d k I (i+1) G x) := by
  have h1 : a / (2*k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hh := exp_mean (options d univ G)
    (fun p => loss d k I i (link G p.1 p.2) (x-stepSize d G))
    (loss_pos _ _ _ _ _ _) (fun _ => loss_pos _ _ _ _ _ _)
    (div_nonneg ha (by positivity)) h1 (loss_step s hi k x)
  simpa only [delay,div_mul_eq_mul_div,← mul_div_assoc] using hh

end LateClique
