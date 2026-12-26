module

public import NetAccuracy.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An upper limit for every prescribed budget, attained for positive
degree lists whose maximum is small compared with the birthday scale. -/

public section

namespace NetAccuracy

open Filter Topology

variable (d : (i : ℕ) → Fin (i+1+1) → ℕ) {a r b : ℝ}

/-- Any constant larger than the positive root eventually bounds the mean
fraction, regardless of the degree allocation. -/
theorem eventually_upper (ha : 1 < a) (hr : 0 < r) (he : r = 1-Real.exp (-a*r))
    (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a)) (hb : r < b) :
    ∀ᶠ i in atTop, mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1) < b := by
  obtain ⟨x, hxr, hxb⟩ := exists_between hb
  have hx := hr.trans hxr
  have hu := ratio (show 0 < a by linarith) hr hxr
  rw [← he, mul_comm x] at hu
  have hp : 1-x < Real.exp (-a*x) := by
    have := (mul_lt_mul_iff_right₀ hr).mp hu
    linarith
  have hw := avoid_top.mul (Real.continuous_exp.continuousAt.tendsto.comp
    ((hd.div avoid_top one_ne_zero).neg.mul_const x))
  simp only [div_one, one_mul, Function.comp_def] at hw
  filter_upwards [(size_top.const_div_atTop 1).eventually_lt_const hx,
    hw.eventually_const_lt hp] with i h1 h2
  exact lt_of_le_of_lt (fraction_upper (d i) _ hx h1.le h2.le) hxb

private lemma eventually_lower (B : ℕ → ℕ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-Real.exp (-a*r)) (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a))
    (hB : ∀ i j, d i j ≤ B i) (h1 : ∀ i j, 1 ≤ d i j)
    (hcap : Tendsto (fun i => ((B i : ℝ)+1)^2 / size i) atTop (𝓝 0)) (hb : b < r) :
    ∀ᶠ i in atTop, b < mean (d i) (i+1+1) / size i := by
  obtain ⟨x, hxb, hxr⟩ := exists_between (max_lt hb hr)
  obtain ⟨hb', hx⟩ := max_lt_iff.mp hxb
  have hx' : x < 1 := hxr.trans (by linarith [Real.exp_pos (-a*r)])
  obtain ⟨δ, hδ, hδ', hs⟩ := choose_margin ha hx hr hxr he
  obtain ⟨c, hc, hc'⟩ := choose_factor x a (δ := δ) hb'
  let k := cut B c
  let R := fun i => ⌊x * size i⌋₊
  have hk : Tendsto (fun i => (k i : ℝ)^2 / size i) atTop (𝓝 0) :=
    cap_limit c hcap
  have hf : Tendsto (fun i => (R i : ℝ)/size i) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.le).comp size_top
  have hh := avoid_top.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.continuous_exp.continuousAt.tendsto.comp ((hd.sub_const δ).neg.mul_const x)))
  simp only [one_mul, Function.comp_def] at hh
  have ht := hf.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (collision_limit hk)).sub ((hd.const_mul 2).div_const (δ^3*c)))
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hc', hd.eventually_const_lt (hδ'.trans ha),
    hh.eventually_const_lt hs, (cut_limit hk).eventually_lt hf hx] with i hval ha' hsur hkr
  have hp := size_pos i
  have hN : (((i+1+1 : ℕ) : ℝ)) = size i := by rw [Nat.cast_add, Nat.cast_one]; rfl
  have hR : (R i : ℝ) ≤ x*size i := Nat.floor_le (mul_pos hx hp).le
  have hRN : R i ≤ i+1 := by
    apply Nat.le_of_lt_succ
    have hh' : (R i : ℝ) < ((i+1+1 : ℕ) : ℝ) := by
      rw [hN]
      exact hR.trans_lt (mul_lt_of_lt_one_left hp hx')
    exact_mod_cast hh'
  have hkr' : 2*k i ≤ R i :=
    Nat.le_of_lt (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hp).mp hkr))
  have hm := margin (k i) (R i) (cut_big B hc i) hx ha' hR hsur.le
  have low := positive_lower (d i) (B i) (k i) (R i) δ hδ hδ'.le
    (cut_big B hc i) hkr' hRN (h1 i) (hB i) hm
  have hbias : 2*((B i : ℝ)+1)*density (d i)/(δ^3*((k i : ℝ)-1)) =
      2*density (d i)/(δ^3*c) := by
    unfold k cut
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rw [hbias] at low
  apply hval.trans_le
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right low hp.le

/-- The positive root is the exact large-population limit for all prescribed
positive lists with limiting mean a and a cap of order o(sqrt(population)). -/
theorem sharp_limit (B : ℕ → ℕ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-Real.exp (-a*r)) (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a))
    (hB : ∀ i j, d i j ≤ B i) (h1 : ∀ i j, 1 ≤ d i j)
    (hcap : Tendsto (fun i => ((B i : ℝ)+1)^2 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 r) := by
  apply tendsto_order.mpr
  exact ⟨fun _ h => eventually_lower d B ha hr he hd hB h1 hcap h,
    fun _ h => eventually_upper d ha hr he hd h⟩

/-- Sparse branching forces a zero limit regardless of the number of lines
on the branching vertices. -/
theorem sparse_limit
    (h : Tendsto (fun i => ((hubs (d i) : ℝ)+1)^2 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) := by
  have hu := h.const_mul 2
  rw [mul_zero] at hu
  have hsq : Tendsto (fun i => (mean (d i) (i+1+1) / size i)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · exact fun i => sq_nonneg _
    intro i
    change (_ / size i)^2 ≤ 2 * (_ / size i)
    have hp := size_pos i
    field_simp
    rw [mul_comm (size i) 2]
    exact birthday (d i) (i+1+1)
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  have hp : 0 ≤ mean (d i) (i+1+1) :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  exact Real.sqrt_sq (div_nonneg hp (size_pos i).le)

end NetAccuracy
