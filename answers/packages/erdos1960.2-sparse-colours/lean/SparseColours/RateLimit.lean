module

public import SparseColours.Tiling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {a b n m Γ q : ℕ} [NeZero q] {s K T u v : ℝ}
open Real (sqrt exp)

open Filter Topology

lemma charge_zero (C : ℝ) : Tendsto (charge C) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C

lemma rate_limit (hq : 3 ≤ q) (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      Tendsto (edgeRate q Γ s) atTop (𝓝 (liminf (edgeRate q Γ s) atTop)) ∧
      ∀ k : ℕ, 12 ≤ k → edgeRate q Γ s k ≤ liminf (edgeRate q Γ s) atTop + charge C k := by
  obtain ⟨K,hK⟩ := location_bound q Γ hq
  let D := 12*K+Γ+1+K+1
  have hk : 0 < K := zero_lt_one.trans_le hK.large
  have hD : 0 < D := by unfold D; positivity
  refine ⟨21*D,by positivity,?_⟩
  intro s hs
  let X := edgeRate q Γ s
  have h₀ : IsBoundedUnder (· ≥ ·) atTop X := isBoundedUnder_of_eventually_ge (a:=0)
    ((eventually_ge_atTop 2).mono fun n hn => (rate_bound q Γ s hn).1)
  have h₁ : IsBoundedUnder (· ≤ ·) atTop X := isBoundedUnder_of_eventually_le (a:=(Γ:ℝ)+1)
    ((eventually_ge_atTop 2).mono fun n hn => (rate_bound q Γ s hn).2)
  have ht (k : ℕ) (hk : 12 ≤ k) : X k ≤ liminf X atTop + charge (21*D) k := by
    rw [← sub_le_iff_le_add]
    exact le_liminf_of_le h₁.isCoboundedUnder_ge
      ((eventually_ge_atTop (k^2)).mono fun _ hn => tiled_lower (size_control hK hs) hk hn)
  refine ⟨tendsto_order.mpr ⟨fun _ h => eventually_lt_of_lt_liminf h h₀,?_⟩,ht⟩
  intro u hu
  filter_upwards [eventually_ge_atTop 12,(charge_zero (21*D)).eventually_lt_const
    (show 0 < u - liminf X atTop by exact sub_pos.mpr hu)] with k hk hc
  exact (ht k hk).trans_lt (by linarith only [hc])

lemma limit_close {X Y E : ℕ → ℝ} {c : ℝ} (hx : Tendsto X atTop (𝓝 c))
    (he : Tendsto E atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |X n-Y n| ≤ E n) :
    Tendsto Y atTop (𝓝 c) := by
  refine Tendsto.squeeze' (f:=Y) (g:=fun n => X n - E n) (h:=fun n => X n + E n)
    (by simpa using hx.sub he) (by simpa using hx.add he) ?_ ?_
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).2]
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).1]

lemma limit_sqrt {X Y : ℕ → ℝ} {c C : ℝ} (hx : Tendsto (fun n => X n / n) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, |X n - Y n| ≤ C*sqrt n) :
    Tendsto (fun n => Y n / n) atTop (𝓝 c) := by
  apply limit_close hx (charge_zero C)
  filter_upwards [h,eventually_ge_atTop 1] with n hn hp
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),div_le_iff₀ (by positivity),charge_mul]
  exact hn

end SparseColours.Occ
