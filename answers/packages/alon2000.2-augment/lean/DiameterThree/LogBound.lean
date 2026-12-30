module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace DiameterThree

/-- The cubic Moore polynomial for regular degree d and diameter three. -/
def poly (d x : ℝ) : ℝ := x^3+x^2-2*(d-1)*x+1-d

-- Outside the central interval, a deficit in the second moment costs polynomial mass.
private lemma outer_lower {t x : ℝ} (ht : 10 ≤ t) (hx : |x| ≤ t^2) (ho : 1 < |x|) :
    2*t^2 ≤ x^2 + 4 * |poly (t^2) x| + 4*t := by
  have hp := le_abs_self (poly (t^2) x)
  have hn := neg_le_abs (poly (t^2) x)
  have ha := abs_nonneg (poly (t^2) x)
  obtain ⟨xl,xr⟩ := abs_le.mp hx
  by_cases h : x^2 ≤ t^2
  · have hxt : |x| ≤ t := by nlinarith [sq_abs x]
    obtain ⟨xt,tx⟩ := abs_le.mp hxt
    rcases lt_abs.mp ho with lo | lo
    · have k := mul_le_mul_of_nonneg_right lo.le
        (show 0 ≤ 2*t^2-x^2 by nlinarith)
      unfold poly at *
      nlinarith only [k,hn,h,tx,ht,mul_nonneg (show 0 ≤ t by linarith)
        (show 0 ≤ t-10 by linarith)]
    · have k := mul_le_mul_of_nonneg_right lo.le
        (show 0 ≤ 2*t^2-x^2 by nlinarith)
      unfold poly at *
      nlinarith only [k,hp,xt,ht,mul_nonneg (show 0 ≤ t by linarith)
        (show 0 ≤ t-10 by linarith)]
  by_cases h' : 2*t^2 ≤ x^2
  · linarith
  have th : t ≤ |x| := by nlinarith [sq_abs x, abs_nonneg x]
  have e : |x| * (2*t^2-x^2) ≤ |poly (t^2) x| + 4*t^2 := by
    rw [← abs_of_nonneg (show 0 ≤ 2*t^2-x^2 by linarith), ← abs_mul]
    unfold poly at *
    apply abs_le.mpr
    constructor <;> nlinarith only [hp,hn,xl,xr,h',ht,sq_nonneg x,sq_nonneg (t-1)]
  apply le_of_mul_le_mul_left _ (show 0 < t by linarith)
  linarith only [e, mul_le_mul_of_nonneg_right th (show 0 ≤ 2*t^2-x^2 by linarith),
    mul_le_mul_of_nonneg_right (show 1 ≤ 4*t by linarith) ha]

private lemma inner_log {t x a : ℝ} (ht : 10 ≤ t) (ha : 2 ≤ a) (hb : a ≤ 3)
    (hi : |x| ≤ 1) (hy : 1+2*x ≠ 0) :
    t^2 * log |1+2*x| ≤
      t^2 * (-log (a*t) - 1) + 15*t + a*t * |poly (t^2) x| := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < a := by linarith
  have h2 := abs_pos.mpr hy
  have h3 := mul_pos h1 h0
  have q := log_le_sub_one_of_pos (mul_pos h2 h3)
  rw [log_mul h2.ne' h3.ne'] at q
  have e : t^2 * |1+2*x| ≤ |poly (t^2) x| + 5 := by
    obtain ⟨xl,xr⟩ := abs_le.mp hi
    obtain ⟨cl,cr⟩ := abs_le.mp (show |x^3| ≤ (1 : ℝ) by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hi)
    have hp := le_abs_self (poly (t^2) x)
    have hn := neg_le_abs (poly (t^2) x)
    rw [← abs_of_nonneg (sq_nonneg t), ← abs_mul, abs_of_nonneg (sq_nonneg t)]
    unfold poly at *
    apply abs_le.mpr
    constructor <;> nlinarith
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg t),
    mul_le_mul_of_nonneg_left e h3.le, mul_le_mul_of_nonneg_right hb h0.le]

private lemma outer_log {t x a : ℝ} (ht : 10 ≤ t) (ha : 2 ≤ a) (hb : a ≤ 3)
    (hs : a^2 = 8) (hy : 1+2*x ≠ 0) :
    t^2 * log |1+2*x| ≤ t^2 * (log (a*t) - 1/2) + x^2/4 + t := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < a := by linarith
  have h2 := abs_pos.mpr hy
  have h3 := mul_pos h1 h0
  have q := log_le_sub_one_of_pos (div_pos h2 h3)
  rw [log_div h2.ne' h3.ne'] at q
  have e : t^2 * (|1+2*x|/(a*t)) = (a*t)*|1+2*x|/8 := by
    rw [← mul_div_assoc, div_eq_div_iff h3.ne' (by norm_num : (8:ℝ) ≠ 0)]
    linarith only [congrArg (fun z : ℝ => z*t^2*|1+2*x|) hs]
  have p : |1+2*x| ≤ 1+2*|x| := by
    simpa [abs_mul] using abs_add_le (1 : ℝ) (2*x)
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg t),e,
    mul_le_mul_of_nonneg_left p h3.le, mul_le_mul_of_nonneg_right hb h0.le,
    sq_nonneg (2*|x| - a*t), sq_abs x, congrArg (fun z : ℝ => z*t^2) hs,h0]

-- Set t = √d, a = √8, L = log (at). The logarithm tangents at 1/(a*t) and a*t
-- give a common majorant after charging the outer interval to x² and |poly d x|.
private lemma log_support {t x a L : ℝ} (ht : 10 ≤ t) (ha : 2 ≤ a) (hb : a ≤ 3)
    (hs : a^2 = 8) (hL : 0 ≤ L) (hlog : L = log (a*t))
    (hx : |x| ≤ t^2) (hy : 1+2*x ≠ 0) :
    t^2 * log |1+2*x| ≤
      t^2 * (-L-1) + (L+1/2)*x^2 + (4*L+1)*|poly (t^2) x| +
      (4*L+16)*t + a*t * (if |x| ≤ 1 then |poly (t^2) x| else 0) := by
  have h0 : 0 < t := by linarith
  have h1 : 0 ≤ 4*L+1 := by positivity
  split
  · rename_i hi
    have q := inner_log ht ha hb hi hy
    rw [← hlog] at q
    linarith only [q, mul_nonneg h1 h0.le, mul_nonneg h1 (abs_nonneg (poly (t^2) x)),
      mul_nonneg (show 0 ≤ L+1/2 by positivity) (sq_nonneg x)]
  · rename_i hi
    have q := outer_log ht ha hb hs hy
    rw [← hlog] at q
    linarith only [q, h0, mul_le_mul_of_nonneg_left (outer_lower ht hx (lt_of_not_ge hi)) h1]

-- The spectral weight w pays the moment terms. The remaining weight uses log |1+2x| ≤ 2L.
private lemma weighted_log {t x a L w : ℝ} (ht : 10 ≤ t) (ha : 2 ≤ a) (hb : a ≤ 3)
    (hs : a^2 = 8) (hL : 0 ≤ L) (hlog : L = log (a*t))
    (hx : |x| ≤ t^2) (hy : 1+2*x ≠ 0) (hw : 0 ≤ w ∧ w ≤ 1) :
    t^2 * log |1+2*x| ≤
      t^2 * (-L-1) + t^2*(3*L+1)*(1-w) + (L+1/2)*(w*x^2) +
      (4*L+1)*(w*|poly (t^2) x|) + (4*L+16)*t +
      a*t * (if |x| ≤ 1 then w*|poly (t^2) x| else 0) := by
  have h0 : 0 < a*t := mul_pos (by linarith) (by linarith)
  have q : log |1+2*x| ≤ 2*L := by
    have p : |1+2*x| ≤ 1+2*|x| := by
      simpa [abs_mul] using abs_add_le (1 : ℝ) (2*x)
    have r : |1+2*x| ≤ (a*t)*(a*t) := by
      nlinarith only [p, hx, ht, sq_nonneg (t-1), congrArg (fun z : ℝ => z*t^2) hs]
    have k := log_le_log (abs_pos.mpr hy) r
    rw [log_mul h0.ne' h0.ne', ← hlog] at k
    linarith
  have u := mul_le_mul_of_nonneg_left (log_support ht ha hb hs hL hlog hx hy) hw.1
  have v := mul_le_mul_of_nonneg_left q (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hw.2))
  have z := mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ (4*L+16)*t from
    mul_nonneg (by positivity) (by linarith))
  split_ifs at u ⊢ <;> linarith only [u,v,z]

private lemma sum_obstruction {V : Type} [Fintype V] [Nonempty V]
    {t a L c K : ℝ} (ht : 10 ≤ t) (ha : 2 ≤ a) (hb : a ≤ 3)
    (hs : a^2 = 8) (hL : 0 ≤ L) (hlog : L = log (a*t))
    (hcut : (a*c-1)*t/2 + (3*K+9)*L + K + 35/2 + 10*a*c < 0)
    (x w : V → ℝ) (hx : ∀ i, |x i| ≤ t^2) (hy : ∀ i, 1 + 2*x i ≠ 0)
    (hdet : 0 ≤ ∑ i, log |1+2*x i|) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hloss : (∑ i, (1-w i)) * t ≤ K * Fintype.card V)
    (hmom : (∑ i, w i * (x i)^2) ≤ Fintype.card V * (t^2 + t))
    (hpoly : (∑ i, w i * |poly (t^2) (x i)|) ≤ Fintype.card V * t)
    (hcent : (∑ i, if |x i| ≤ 1 then w i * |poly (t^2) (x i)| else 0) ≤
      (1/2 + 10 / t) * (c * Fintype.card V * t)) : False := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < a := by linarith
  have v := sum_le_sum (s := univ) fun i _ =>
    weighted_log ht ha hb hs hL hlog (hx i) (hy i) (hw i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ] at v
  have e : (1/2+10/t)*(c*Fintype.card V*t) = (t/2+10)*(c*Fintype.card V) := by
    field_simp
  rw [e] at hcent
  have p := mul_le_mul_of_nonneg_left hloss (show 0 ≤ t*(3*L+1) by positivity)
  have q := mul_le_mul_of_nonneg_left hmom (show 0 ≤ L+1/2 by positivity)
  have r := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 4*L+1 by positivity)
  have u := mul_le_mul_of_nonneg_left hcent (mul_pos h1 h0).le
  have hneg := mul_neg_of_pos_of_neg
    (mul_pos (show 0 < (Fintype.card V : ℝ) by positivity) h0) hcut
  linarith only [hneg, mul_nonneg (sq_nonneg t) hdet, v, p, q, r, u]

-- The linear term has negative slope for a*c < 1. A logarithm tangent with
-- sufficiently small positive slope gives a cutoff uniform in the index set.
private lemma log_cutoff {a c K : ℝ} (ha : 0 < a) (hc : a*c < 1) (hK : 0 < K) :
    ∃ t₀ : ℝ, 10 ≤ t₀ ∧ ∀ t ≥ t₀,
      (a*c-1)*t/2 + (3*K+9)*log (a*t) + K + 35/2 + 10*a*c < 0 := by
  let A := 3*K+9
  let B := K+35/2+10*a*c
  let η := (1-a*c)/4
  let b := η/A
  have hA : 0 < A := by unfold A; positivity
  have hη : 0 < η := by unfold η; linarith
  have hb : 0 < b := div_pos hη hA
  have eq : A*b = η := mul_div_cancel₀ _ hA.ne'
  obtain ⟨t₀,h⟩ := exists_gt (max 10 ((A*log (a/b)+B)/η))
  refine ⟨t₀, (le_max_left _ _).trans h.le, fun t ht => ?_⟩
  have ht' := h.trans_le ht
  have ht0 : 0 < t := by linarith [le_max_left 10 ((A*log (a/b)+B)/η)]
  have e := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt ht')
  have m : log (a*t) ≤ log (a/b) + b*t - 1 := by
    rw [show a*t = (a/b)*(b*t) by field_simp,
      log_mul (div_pos ha hb).ne' (mul_pos hb ht0).ne']
    linarith only [log_le_sub_one_of_pos (mul_pos hb ht0)]
  have p := mul_le_mul_of_nonneg_left m hA.le
  have q := congrArg (fun y : ℝ => y*t) eq
  unfold η A B at *
  linarith only [e, p, q, hK]

/-- The shifted determinant obstructs a concentration of the middle spectrum. -/
theorem logObstruction (c K : ℝ) (hc : 0 < c) (hc' : c < 1 / Real.sqrt 8) (hK : 0 < K) :
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d → ∀ (V : Type) [Fintype V] [Nonempty V] (x w : V → ℝ),
      (∀ i, |x i| ≤ d) → (∀ i, 1 + 2*x i ≠ 0) →
      0 ≤ ∑ i, Real.log |1 + 2*x i| →
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∑ i, (1-w i)) * Real.sqrt d ≤ K * Fintype.card V →
      (∑ i, w i * (x i)^2) ≤ Fintype.card V * (d + Real.sqrt d) →
      (∑ i, w i * |poly d (x i)|) ≤ Fintype.card V * Real.sqrt d →
      (∑ i, if |x i| ≤ 1 then w i * |poly d (x i)| else 0) ≤
        (1/2 + 10 / Real.sqrt d) * (c * Fintype.card V * Real.sqrt d) → False := by
  let a := Real.sqrt 8
  have h0 : 0 < a := by unfold a; positivity
  have hs : a^2 = 8 := Real.sq_sqrt (by norm_num)
  have ha : 2 ≤ a := by nlinarith
  have hb : a ≤ 3 := by nlinarith
  have hprod : a*c < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ h0).mp hc'
  obtain ⟨t₀,hbase,htail⟩ := log_cutoff h0 hprod hK
  refine ⟨t₀^2, fun d hd V inst inh x w hx hy hdet hw hloss hmom hpoly hcent => ?_⟩
  set t := Real.sqrt d
  have htd : d = t^2 := (Real.sq_sqrt ((sq_nonneg t₀).trans hd)).symm
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht₀ : t₀ ≤ t := by nlinarith
  have ht : 10 ≤ t := hbase.trans ht₀
  have hL : 0 ≤ log (a*t) := log_nonneg (by nlinarith)
  rw [htd] at hx hmom hpoly hcent
  exact sum_obstruction ht ha hb hs hL rfl (htail t ht₀) x w hx hy hdet hw hloss hmom hpoly hcent

end DiameterThree
