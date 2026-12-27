module

public import MatchingRatio.Rounding

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

open Real

variable {I : Type*} [Fintype I] {idx : V → I} {w : I → ℝ} {B' : ℝ}

/-- Bands of heights. Their upper endpoints are heights, with repetitions allowed. -/
structure Bands (G : Edges V) (b : Finset V → ℝ) (idx : V → I) (w : I → ℝ)
    (L : ℝ) : Prop where
  one : 1 ≤ L
  attain : ∀ i, ∃ x, w i = height G b x
  range : ∀ x, height G b x ≤ w (idx x) ∧ w (idx x) ≤ height G b x * L

omit [Fintype I] in
theorem bands_of_order (h : Model G b K) (o : Bands G b idx w B')
    {m : ℝ} (mp : 0 < m) {f : I → ℕ} {r : ℕ} (lim : ∀ i, f i ≤ r)
    (low : ∀ a d, f a + f d < r →
      log (w a) + log (w d) + log (scale G K * B'^2) < log m)
    (top : ∀ a d, r < f a + f d →
      log m + log (scale G K * B'^2) < log (w a) + log (w d))
    (pair : ∀ a d e i, f e + f i < f a + f d →
      log (w e) + log (w i) + log (scale G K * B'^2) < log (w a) + log (w d)) :
    Separated G b (fun x => f (idx x)) r m (scale G K) := by
  have bp := zero_lt_one.trans_le o.one
  have cmp (x) : log (height G b x) ≤ log (w (idx x)) ∧
      log (w (idx x)) ≤ log (height G b x) + log B' := by
    have p := h.h_pos x
    obtain ⟨a,d⟩ := o.range x
    rw [← log_mul p.ne' bp.ne']
    exact ⟨log_le_log p a,log_le_log (p.trans_le a) d⟩
  have eq (x : V) : log (scale G K * B'^2) = log (scale G K) + 2 * log B' := by
    rw [log_mul (zero_lt_one.trans (h.scale_gt x)).ne' (by positivity),log_pow]
    norm_num
  apply order_to_gap (fun x => lim (idx x))
  · intro v x l
    have a := h.h_pos v
    have c := h.h_pos x
    have p := zero_lt_one.trans (h.scale_gt x)
    apply (log_le_log_iff (by positivity) mp).mp
    rw [log_mul (by positivity) p.ne',log_mul a.ne' c.ne']
    linarith [(cmp v).1,(cmp x).1,eq x,log_nonneg o.one,low _ _ l]
  · intro v x l
    have a := h.h_pos v
    have c := h.h_pos x
    have p := zero_lt_one.trans (h.scale_gt x)
    apply (log_le_log_iff (by positivity) (mul_pos a c)).mp
    rw [log_mul mp.ne' p.ne',log_mul a.ne' c.ne']
    linarith [(cmp v).2,(cmp x).2,eq x,top _ _ l]
  intro v x y z l
  have a := h.h_pos v
  have c := h.h_pos x
  have d := h.h_pos y
  have e := h.h_pos z
  have p := zero_lt_one.trans (h.scale_gt x)
  apply (log_le_log_iff (by positivity) (mul_pos a c)).mp
  rw [log_mul (by positivity) p.ne',log_mul a.ne' c.ne',log_mul d.ne' e.ne']
  linarith [(cmp v).2,(cmp x).2,(cmp y).1,(cmp z).1,eq x,pair _ _ _ _ l]

end MatchingRatio
