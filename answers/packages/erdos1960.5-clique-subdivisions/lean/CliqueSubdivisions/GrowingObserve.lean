module

public import CliqueSubdivisions.GrowingCounts
public import CliqueSubdivisions.PivotCapture

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Pivot Forest Histogram

variable {n D : ℕ} {α β γ ε : ℝ}

variable {z p t : ℝ}

lemma profile_bound (h : Admissible D γ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, prob (weights D γ n)
      (fun S => ¬ Box D (location D γ n) S) ≤ ε := by
  obtain ⟨C,_,he⟩ := concentration (eventually_pos D γ) h.zero h.fast ε hε
  have hη := (Real.tendsto_sqrt_atTop.comp (grows h.fast)).const_div_atTop C
  filter_upwards [he,eventually_gt_atTop 0,
    h.zero.eventually_le_const (show (0:ℝ) < 1/10000 by norm_num),
    hη.eventually_le_const (show (0:ℝ) < 1/24 by norm_num)]
    with n hp hn hz hc
  have ht := location_pos hn D γ
  have ht' := tilt hn D γ
  refine le_trans (prob_mono (weights_nonneg _ _ _) ?_) hp
  intro S hs hg
  exact hs (box_of_near hn ⟨saddle_pos hn _ _,hz⟩ ht
    (by linarith only [ht,ht']) (by linarith only [ht,ht']) hc hg)

private lemma choose_eq (n : ℕ) : ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    ring

private lemma mean_bounds (hn : 0 < n) (hz : 0 < z) (hs : z ≤ 1/16) (hg : 96 ≤ n*z)
    (hp : p = probAt n z) :
    ((n.choose 2:ℕ):ℝ) * p ≤ n ∧
    |2 * (((n.choose 2:ℕ):ℝ) * p) - n - n*z/2| ≤ n*z/8 := by
  subst p
  have hpos : (0:ℝ) < n := by positivity
  have hp := (Growth.probAt_mem n z).1
  obtain ⟨hl,hu⟩ := Growth.probAt_bounds hn hz (by linarith only [hs])
  have hq : z^2 ≤ z/16 := by linarith only [mul_le_mul_of_nonneg_left hs hz.le]
  have ht : n * probAt n z ≤ 2 := by linarith only [hu,hq,hs]
  have hl' := mul_le_mul_of_nonneg_left hl hpos.le
  rw [mul_sub,mul_div_cancel₀ _ hpos.ne'] at hl'
  have hu' := mul_le_mul_of_nonneg_left hu hpos.le
  rw [choose_eq]
  have ht' := mul_le_mul_of_nonneg_left ht hpos.le
  have hp' := mul_nonneg hpos.le hp
  refine ⟨by linarith only [ht',hp'],abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hl',ht,hg]
  · linarith only [hu',mul_le_mul_of_nonneg_left hq hpos.le,hp',hg]

private lemma deviate {m y : ℝ} (hn : 0 < n) (hz : z * factorD D n = 2 * t)
    (hm : |2 * m - n - n*z/2| ≤ n*z/8)
    (he : t/2 ≤ |rescaled n D y - t|) : n*z/16 ≤ |y-m| := by
  have hp : (0:ℝ) < n := by positivity
  have hf := factor_pos hn D
  have hr : rescaled n D y - t = (2*y-n-n*z/2)*(factorD D n/n) := by
    rw [rescaled,width,Real.rpow_sub hp,Real.rpow_one]
    change (2*y-n)/(n/factorD D n)-t = _
    rw [show t = z*factorD D n/2 by linarith only [hz]]
    field_simp
  have hl : t/2 = n*z/4 * (factorD D n/n) := by
    field_simp
    linarith only [hz]
  rw [hr,hl,abs_mul,abs_of_pos (div_pos hf hp)] at he
  have hh := le_of_mul_le_mul_right he (div_pos hf hp)
  contrapose! hh
  obtain ⟨hl',hu'⟩ := abs_le.mp hm
  obtain ⟨hx,hy⟩ := abs_lt.mp hh
  exact abs_lt.mpr ⟨by linarith only [hl',hx],by linarith only [hu',hy]⟩
lemma deviation_bound (hn : 0 < n) (hz : 0 < z) (hs : z ≤ 1/16)
    (hg : 96 ≤ n*z) (ht : z * factorD D n = 2 * t) :
    prob (independent (probAt n z)) (fun S : EdgeSet n =>
      t/2 ≤ |rescaled n D S.card - t|) ≤ 256/((n:ℝ)*z^2) := by
  let p := probAt n z
  let μ := ((n.choose 2:ℕ):ℝ)*p
  have hp : 0 ≤ p := (Growth.probAt_mem n z).1
  have hμ : 0 ≤ μ := by unfold μ; positivity
  let w : EdgeSet n → ℝ := independent p
  have hw : ∀ S, 0 ≤ w S := independent_nonneg hp (Growth.probAt_mem n z).2
  have hd : 0 < n*z/16 := by positivity
  obtain ⟨h₁,h₂⟩ := mean_bounds hn hz hs hg (p := p) rfl
  have h := prob_sq_bound hw (fun S => 1*(S.card:ℝ)+ -μ) hd
  refine le_trans (prob_mono hw ?_) (le_trans h ?_)
  · intro S he
    rw [one_mul,← sub_eq_add_neg]
    exact deviate hn ht h₂ he
  · unfold w
    rw [independent_sq,one_mul,one_pow,one_mul,add_neg_cancel,sq,zero_mul,add_zero]
    calc
      _ ≤ (n:ℝ)/(n*z/16)^2 :=
        div_le_div_of_nonneg_right ((mul_le_of_le_one_right hμ (sub_le_self _ hp)).trans h₁)
          (sq_nonneg _)
      _ = _ := by field_simp; ring

lemma Admissible.deviation (h : Admissible D γ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, prob (weights D γ n) (fun S =>
      location D γ n / 2 ≤ |rescaled n D S.card - location D γ n|) ≤ ε := by
  have hg := grows h.fast
  filter_upwards [eventually_gt_atTop 0,hg.eventually (eventually_ge_atTop 96),
    h.zero.eventually_le_const (show (0:ℝ) < 1/16 by norm_num),
    (hg.const_div_atTop 256).eventually_le_const hε] with n hn hm hs he
  have hp := saddle_pos hn D γ
  have hu : saddle D γ n ≤ 1 := by linarith only [hs]
  have h₃ : n*saddle D γ n ^ 3 ≤ n*saddle D γ n ^ 2 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hu) (by positivity)
  have h₂ : n*saddle D γ n ^ 2 ≤ n*saddle D γ n := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hu) (by positivity)
  apply (deviation_bound hn hp hs (hm.trans (h₃.trans h₂)) (tilt hn D γ)).trans
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) h₃).trans he

lemma prefix_bound (D : ℕ) (γ t : ℝ) (E : EdgeSet n → Prop) :
    prob (weights D γ n) E ≤
      prob uniformOrder (observe D t E) + prob (weights D γ n)
        (fun S => t/2 ≤ |rescaled n D S.card - t|) := by
  have h := mixture_le (weights_nonneg D γ n)
    (fun S => t/2 ≤ |rescaled n D S.card - t|)
    (fun S => prob uniformOrder (fun π => E (reveal π S.card)))
    (fun _ => prob uniformOrder (observe D t E))
    (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
    (fun _ => prob_nonneg uniform_nonneg _) (fun S hs => prob_mono uniform_nonneg
      (fun π he => ⟨S.card,lt_of_not_ge hs,he⟩))
  rw [← sum_mul,weights_sum,one_mul] at h
  unfold weights
  rw [random_prefix]
  exact h


end

end CliqueSubdivisions.GrowingPivot.Bracket
