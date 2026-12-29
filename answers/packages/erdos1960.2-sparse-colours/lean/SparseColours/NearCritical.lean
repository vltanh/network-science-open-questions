module

public import SparseColours.CrossLaw

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n m r R q Γ : ℕ} [NeZero q] {s c C y : ℝ}
open Real (sqrt exp)

open Filter Topology

variable {u : ℝ}

/-- Keep the quantile away from the two endpoints at finite size. -/
def level (u : ℝ) (n : ℕ) := max (charge 1 n) (min u (1 - charge 1 n))

lemma level_limit (hu : 0 ≤ u) (hu' : u ≤ 1) : Tendsto (level u) atTop (𝓝 u) := by
  have ht := ((charge_zero 1).max ((tendsto_const_nhds (x:=u)).min
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (charge_zero 1))))
  rw [sub_zero,min_eq_left hu',max_eq_right hu] at ht
  exact ht

lemma level_bound (u : ℝ) (hn : 4 ≤ n) :
    0 < charge 1 n ∧ charge 1 n ≤ level u n ∧ level u n ≤ 1 - charge 1 n := by
  have hh : charge 1 n ≤ 1/2 := by
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    exact Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  exact ⟨by unfold charge; positivity,le_max_left _ _,
    max_le (by linarith only [hh]) (min_le_right _ _)⟩

lemma cross_reverse {p a b : ℝ} (hn : 4 ≤ n) (hp : charge 1 n ≤ p)
    (hh : b ≤ a → (a-b)^2*p ≤ C*n) :
    a/n-b/n ≤ sqrt (charge C n) := by
  rcases le_total b a with he|he
  · apply Real.le_sqrt_of_sq_le
    have hh' := cross_normalize (show 0 < n by omega) (hh he)
    have h := (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans hh'
    apply le_of_mul_le_mul_right _ (show 0 < charge 1 n by unfold charge; positivity)
    refine h.trans_eq ?_
    rw [charge,charge,div_mul_div_comm,← sq,Real.sq_sqrt (by positivity),mul_one]
  · exact (sub_nonpos.mpr (div_le_div_of_nonneg_right he (by positivity))).trans
      (Real.sqrt_nonneg _)

def selectAt (q : ℕ) [NeZero q] (n r : ℕ) (u : ℝ) :=
  crossingQuantile (Fin n) q r (level u n)

lemma select_pos (q : ℕ) [NeZero q] (r : ℕ) (u : ℝ) (hn : 4 ≤ n) :
    0 < selectAt q n r u := by
  obtain ⟨hp,h,h'⟩ := level_bound u hn
  exact crossing_pos _ _ _ (hp.trans_le h) (by linarith)

lemma select_distance (q : ℕ) [NeZero q] (r : ℕ) (u : ℝ) (hn : 4 ≤ n)
    (h : CrossLaw y C n (failureProb (Fin n) q r)) :
    |y/n - (selectAt q n r u:ℝ)/n| ≤ sqrt (charge C n) + 1/n := by
  obtain ⟨hp,h₁,h₂⟩ := level_bound u hn
  let k := selectAt q n r u
  have hk := select_pos q r u hn
  have hl := h₁.trans (crossing_cdf (Fin n) q r (by linarith : level u n ≤ 1))
  have hr := before_crossing (show k-1 < crossingQuantile (Fin n) q r (level u n) from
    Nat.sub_lt hk zero_lt_one)
  have hh : charge 1 n ≤ 1 - failureProb (Fin n) q r (k-1) := by linarith only [hr,h₂]
  have he := cross_reverse hn hh (h.above (k-1))
  rw [Nat.cast_sub (show 1 ≤ k from hk),Nat.cast_one,sub_div] at he
  rw [abs_le]
  constructor
  · change -(sqrt (charge C n) + 1/n) ≤ y/n - (k:ℝ)/n
    linarith only [he]
  · exact (cross_reverse hn hl (h.below k)).trans (le_add_of_nonneg_right (by positivity))


lemma select_atom (q : ℕ) [NeZero q] (r : ℕ) (u : ℝ) (hn : 4 ≤ n)
    (h : ∀ m, m < selectAt q n r u →
      failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m ≤ C) :
    |level u n - failureProb (Fin n) q r (selectAt q n r u)| ≤ C := by
  obtain ⟨hp,_,h₂⟩ := level_bound u hn
  have hl : level u n ≤ failureProb (Fin n) q r (selectAt q n r u) :=
    crossing_cdf (Fin n) q r (by linarith : level u n ≤ 1)
  let k := selectAt q n r u
  have hk : k-1 < k := Nat.sub_lt (select_pos q r u hn) zero_lt_one
  have he := h _ hk
  rw [Nat.sub_add_cancel (show 1 ≤ k from select_pos q r u hn)] at he
  have hr : failureProb (Fin n) q r (k-1) < level u n := before_crossing hk
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  change -(level u n - failureProb (Fin n) q r k) ≤ _
  linarith only [he,hr]

theorem critical_probabilities (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q s)) ∧
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) := by
  obtain ⟨C,_,h⟩ := cross_limit hq hr
  let k := fun n => selectAt q n (r n) u
  have hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (threshold q s)) := by
    have ht := (charge_zero C).sqrt.add ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1)
    rw [Real.sqrt_zero,zero_add] at ht
    refine limit_close (mean_location hq hs hr) ht ?_
    filter_upwards [h,eventually_ge_atTop 4] with n hv hn
    exact select_distance q (r n) u hn hv
  obtain ⟨Γ,hΓ⟩ := exists_nat_gt (threshold q s)
  have he : ∀ᶠ n : ℕ in atTop, k n ≤ Γ*n ∧ k n < n.choose 2 := by
    filter_upwards [eventually_budget hk hΓ,eventually_ge_atTop (2*Γ+2)] with n hb hn
    exact ⟨hb,hb.trans_lt (many_edges hn)⟩
  let m := fun n => min (k n) (n.choose 2)
  have hm : ∀ᶠ n in atTop, m n = k n := he.mono fun _ hh => min_eq_left hh.2.le
  refine ⟨m,fun n => min_le_right _ _,hk.congr' ?_,?_⟩
  · filter_upwards [hm] with n hn
    rw [hn]
  obtain ⟨D,_,hd⟩ := simple_atom Γ
  refine limit_close (level_limit hu hu') (charge_zero D) ?_
  filter_upwards [hm,he,eventually_ge_atTop 4] with n hm' hb hn
  rw [hm']
  apply select_atom _ _ _ hn
  intro l hl
  have hl' : l < k n := hl
  have hh := hd (V:=Fin n) (by simpa) q hq (r n) l
    (by simpa only [Fintype.card_fin] using hl'.le.trans hb.1)
    (by simpa only [Fintype.card_fin] using hl'.trans hb.2)
  rw [Fintype.card_fin] at hh
  exact hh

end SparseColours.Occ
