module

public import SparseColours.Slope
public import SparseColours.SlopeChordDefs

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology

variable {n k m : ℕ} {s t x y ε : ℝ}
variable (q : ℕ) [NeZero q]

/-- Remove one occurrence from a graph optimally coloured before removal.
Each error can be saved at least once among the possible choices. -/
lemma erase_value (g : Graph (Fin n)) :
    mark (fun y _ => value q y) g ≤ ((g.card:ℝ)-1) * value q g := by
  obtain ⟨c,hc⟩ := exists_opt q g
  have h : mark (fun y e => value q y +
      (if c e.val.1 = c e.val.2 then (1:ℝ) else 0)) g ≤
      mark (fun y e => value q (e ::ₘ y)) g := by
    refine mark_le _ ?_
    rintro y e rfl
    rw [value,value,← hc,cost_cons,Nat.cast_add,add_comm]
    exact add_le_add (by split <;> simp) (Nat.cast_le.mpr (opt_le q y c))
  rw [mark_add,cost_mark,hc,mark_full] at h
  unfold value at h ⊢
  linarith only [h]

lemma erase_draws (hn : 2 ≤ n) (m : ℕ) :
    (m+1:ℝ)*ordinary q n m ≤ m*ordinary q n (m+1) := by
  have := inside_nonempty hn
  have h := draws_le (erase_value (n:=n) q) (m+1) 0
  have he : draws (fun g : Graph (Fin n) => ((g.card:ℝ)-1)*value q g) (m+1) 0 =
      draws (fun g => (m:ℝ)*value q g) (m+1) (0 : Graph (Fin n)) := by
    refine draws_congr _ _ fun g hg => ?_
    simp [hg]
  rw [draws_mark,he,draws_mul] at h
  simpa only [ordinary,avg_const] using h

/-- Expected fraction of monochromatic occurrences is nondecreasing
in the sample size. -/
lemma thinning_draws (hn : 2 ≤ n) (hk : k ≤ m) :
    (m:ℝ)*ordinary q n k ≤ k*ordinary q n m := by
  induction m, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    rw [Nat.cast_succ]
    by_cases hm : m = 0
    · have hk : k = 0 := by omega
      rw [hm,hk]
      simpa using erase_draws q hn 0
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    have h := erase_draws q hn m
    linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ (m+1:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)]

lemma finite_chord (hn : 2 ≤ n) (hk : k ≤ m) (r w : ℕ) :
    (m/(n:ℝ))*(r/(n:ℝ)*(1-iidGood q n r k)) ≤
    (k/(n:ℝ))*(w/(n:ℝ) + m/(n:ℝ)*(1-iidGood q n w m)) := by
  have hl := mul_le_mul_of_nonneg_left (ordinary_low q hn k r) (Nat.cast_nonneg m)
  have hu := mul_le_mul_of_nonneg_left (ordinary_high q hn m w) (Nat.cast_nonneg k)
  field_simp
  linarith only [hl,hu,thinning_draws q hn hk]

lemma chord_densities (hq : 3 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : threshold q s < x) (hxy : x ≤ y) (hy : y < threshold q t) :
    y*s ≤ x*t := by
  have hx' : 0 ≤ x := by linarith only [hx,(threshold_location q hq hs).1]
  have hy' := hx'.trans hxy
  have hl := (iid_budget hq hs hx').2 hx
  have hu := (iid_budget hq ht hy').1 hy
  have h₁ := (budget_limit hy').mul ((budget_limit hs).mul (hl.const_sub 1))
  have h₂ := (budget_limit hx').mul ((budget_limit ht).add
    ((budget_limit hy').mul (hu.const_sub 1)))
  rw [sub_zero,mul_one] at h₁
  rw [sub_self,mul_zero,add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact finite_chord q hn (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n))) (budget s n) (budget t n)

lemma thinning (hq : 3 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) :
    t * (threshold q t - threshold q s) ≤ (t-s) * threshold q t := by
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have hq' := Nat.cast_nonneg (α:=ℝ) q
  have hgap : threshold q s < threshold q t := by
    linarith only [chord_strict hq hs hst,mul_nonneg hq' (sub_nonneg.mpr hst.le)]
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx := hd.const_add (threshold q s)
  have hy := hd.const_sub (threshold q t)
  rw [add_zero] at hx
  rw [sub_zero] at hy
  have h : threshold q t * s ≤ threshold q s * t := by
    refine le_of_tendsto_of_tendsto (hy.mul_const s) (hx.mul_const t) ?_
    have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    filter_upwards [hpos,hx.eventually_lt hy hgap] with d hd hxy
    exact chord_densities q hq hs (hs.trans hst.le)
      (lt_add_of_pos_right _ hd) hxy.le (sub_lt_self _ hd)
  linarith only [h]

lemma chord_uniform (hq : 3 ≤ q) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s < t →
      (q:ℝ) < (threshold q t - threshold q s)/(t-s) ∧
      (threshold q t - threshold q s)/(t-s) < (q:ℝ)+ε := by
  have hu := (optimal hq).eventually_lt_const (lt_add_of_pos_right (q:ℝ) hε)
  filter_upwards [hu] with t ht
  intro s hs hst
  have hd := sub_pos.mpr hst
  refine ⟨(lt_div_iff₀ hd).mpr (chord_strict hq hs hst),lt_of_le_of_lt ?_ ht⟩
  rw [div_le_div_iff₀ hd (hs.trans_lt hst)]
  linarith only [thinning q hq hs hst.le]

end SparseColours.Occ.Slope

namespace SparseColours.Occ

theorem chord_limit : ChordLimit where
  thinning q _ hq := Slope.thinning q hq
  uniform q _ hq := Slope.chord_uniform q hq

end SparseColours.Occ
