module

public import MayerRatios.Activity
public import MayerRatios.Cavity
public import MayerRatios.Mass
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

namespace MayerRatios.Suscept

open Filter Topology Finset
open scoped Classical
noncomputable section

private def tilt (x : ℝ) (u : ℕ → ℝ) (n : ℕ) := u n * x^n

private lemma tilt_product (x : ℝ) (u v : ℕ → ℝ) :
    convolution (tilt x u) (tilt x v) = tilt x (convolution u v) := by
  funext n
  unfold tilt convolution
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_mul_mul_comm (u i),← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

private lemma scale_branch {c : ℕ → ℝ} {r α : ℝ} (hr : 0 ≤ r)
    (hb : ∀ n : ℕ, (n+1:ℝ) * c (n+1) ≤ 2 * convolution c c n +
      α * forward (convolution (convolution c c) c) n) (n : ℕ) :
    let v := tilt r c
    (n+1:ℝ) * v (n+1) ≤ (2*r) * convolution v v n +
      (α*r^2) * forward (convolution (convolution v v) v) n := by
  intro v
  unfold v
  rw [tilt_product,tilt_product]
  have hs (w : ℕ → ℝ) :
      r^2 * forward (tilt r w) n = forward w n * r^(n+1) := by
    cases n with
    | zero => simp [forward]
    | succ n => simp [forward,tilt,pow_succ]; ring
  rw [mul_assoc α,hs]
  unfold tilt
  have h := mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hr (n+1))
  rw [pow_succ] at h ⊢
  linarith only [h]

private lemma beyond_radius {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (z : ℝ) (hz : 1 < z) :
    let c := fun j : ℕ => (j+1:ℝ) * rooted f j
    let r := (growth f)⁻¹
    ¬ Summable (fun j => tilt r c j * z^j) := by
  intro c r hs
  let w := radius f * z
  obtain ⟨hR,_,_,hNot⟩ := activityLaw hd hf
  have hz₀ : 0 < z := one_pos.trans hz
  have hw : 0 < w := mul_pos hR hz₀
  have hC : 0 < mass f := hf.pos
  have hcw : mass f*w = r*z := by
    unfold w r radius
    have hg : 0 < growth f := Real.exp_pos _
    field_simp
  have hwr : radius f < ‖(w:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg hw.le]
    exact lt_mul_of_one_lt_right hR hz
  apply hNot w hwr
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (hs.mul_left w) fun n => ?_
  have hu := zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1
  have hn : 0 < (n+1:ℝ) := by positivity
  rw [norm_mul,Complex.norm_real,mayer,norm_div,norm_mul,norm_pow,norm_neg,
    Real.norm_of_nonneg hC.le,Real.norm_of_nonneg hu,Real.norm_of_nonneg hn.le,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hw.le,pow_succ]
  have he : mass f^n * rooted f n / (n+1:ℝ) * (w^n*w) =
      w*((rooted f n / (n+1:ℝ))*r^n*z^n) := by
    rw [mul_assoc (rooted f n / (n+1:ℝ)),← mul_pow,← hcw,mul_pow]
    ring
  rw [he]
  unfold tilt c
  have hr : 0 < r := inv_pos.mpr (Real.exp_pos _)
  have hle : rooted f n / (n+1:ℝ) ≤ (n+1:ℝ) * rooted f n := by
    have h₁ : 1 ≤ (n+1:ℝ) := by simp
    exact (div_le_self hu h₁).trans (le_mul_of_one_le_left hu h₁)
  gcongr

private lemma positive_mark {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (j : ℕ) : 0 ≤ (j+1:ℝ) * rooted f j :=
  mul_nonneg (by positivity) (zero_le_one.trans ((growthBounds hd hf).2.2.1 j).1)

/-- A lower bound on the cumulative susceptibility at the critical radius. -/
theorem markedMass {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hb : ∀ n : ℕ,
      let c := fun j : ℕ => (j+1:ℝ) * rooted f j
      let α := 2 * (rooted f 2 - 1)
      (n+1:ℝ) * c (n+1) ≤ 2 * convolution c c n +
        α * forward (convolution (convolution c c) c) n)
    (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    H - (2*r*H^2 + α*r^2*H^3)/(N+1:ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (j+1:ℝ) * rooted f j * r^j := by
  intro r α
  have hr : 0 < r := inv_pos.mpr (Real.exp_pos _)
  have ha : 0 ≤ α := by unfold α; linarith [(initialGrowth hd hf).2.2]
  let c := fun j : ℕ => (j+1:ℝ) * rooted f j
  exact critical_mass (f := tilt r c) (a := 2*r) (b := α*r^2)
    (by positivity) (by positivity) hH
    (fun n => mul_nonneg (positive_mark hd hf n) (pow_nonneg hr.le n))
    (beyond_radius hd hf) (scale_branch hr.le hb) N

private lemma inside {c : ℕ → ℝ} {g x : ℝ} (hg : 0 < g) (hc : ∀ n, 0 ≤ c n)
    (hu : ∀ n, c n ≤ (n+1:ℝ)*g^n) (hx : 0 ≤ x) (hr : x < g⁻¹) :
    Summable (tilt x c) := by
  have h : g*x < 1 := by
    rw [inv_eq_one_div,lt_div_iff₀ hg,mul_comm] at hr
    exact hr
  have hz : ‖g*x‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact h
  have hs : Summable (fun n : ℕ => (n+1:ℝ)*(g*x)^n) := by
    simpa [add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
      (summable_geometric_of_lt_one (by positivity) h)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hc n) (pow_nonneg hx n)) ?_ hs
  intro n
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu n) (pow_nonneg hx _)

private lemma product {u v : ℕ → ℝ} {x a b : ℝ}
    (hu : HasSum (tilt x u) a) (hv : HasSum (tilt x v) b) :
    HasSum (tilt x (convolution u v)) (a*b) := by
  rw [← tilt_product,← hu.tsum_eq,← hv.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm hu.summable.norm hv.summable.norm

private lemma shift {u : ℕ → ℝ} {x a : ℝ} (h : HasSum (tilt x u) a) :
    HasSum (tilt x (forward u)) (x*a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [tilt,forward,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    sum_range_one,ite_true,zero_mul,sub_zero]
  refine (h.mul_left x).congr_fun fun n => ?_
  rw [tilt,pow_succ]
  ring

private def diff (c : ℕ → ℝ) (n : ℕ) := (n+1:ℝ)*c (n+1)

private lemma diff_sum {c : ℕ → ℝ} {α x : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hb : ∀ n : ℕ, (n+1:ℝ) * c (n+1) ≤ 2 * convolution c c n +
      α * forward (convolution (convolution c c) c) n)
    (hx : 0 ≤ x) (hs : Summable (tilt x c)) :
    Summable (tilt x (diff c)) ∧
      stepSeries (diff c) x ≤ 2 * stepSeries c x ^ 2 + α * x * stepSeries c x ^ 3 := by
  have hu : HasSum (tilt x c) (stepSeries c x) := hs.hasSum
  have h₂ := product hu hu
  have h₃ := shift (product h₂ hu)
  have h := (h₂.mul_left (2:ℝ)).add (h₃.mul_left α)
  have hle (n : ℕ) : tilt x (diff c) n ≤ 2 * tilt x (convolution c c) n +
      α * tilt x (forward (convolution (convolution c c) c)) n := by
    simp only [tilt, diff, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hx n)
  have hd : Summable (tilt x (diff c)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg
      (mul_nonneg (by positivity) (hc _)) (pow_nonneg hx n)) hle h.summable
  refine ⟨hd,(hasSum_le hle hd.hasSum h).trans (le_of_eq ?_)⟩
  ring

private lemma derivative {c : ℕ → ℝ} {r x : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hs : Summable (tilt x c)) (hd : ∀ y ∈ Set.Ico 0 r, Summable (tilt y (diff c)))
    (hx : 0 ≤ x) (hr : x < r) :
    HasDerivAt (stepSeries c) (stepSeries (diff c) x) x := by
  obtain ⟨b,hxb,hb⟩ := exists_between hr
  have hb₀ := hx.trans_lt hxb
  let D := fun (n : ℕ) (y : ℝ) => c n * ((n:ℝ) * y^(n-1))
  have hd' (n : ℕ) (y : ℝ) : tilt y (diff c) n = D (n+1) y := by
    simp only [tilt,diff,D,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have maj : Summable (fun n => D n b) := by
    rw [← summable_nat_add_iff 1]
    exact (hd b ⟨hb₀.le,hb⟩).congr fun n => hd' n b
  have bd (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-b) b) : ‖D n y‖ ≤ D n b := by
    have hby : ‖y‖ ≤ b := by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le
    simp only [D,norm_mul,norm_pow,Real.norm_of_nonneg (hc n),Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hby _) (Nat.cast_nonneg _)) (hc n)
  have hx' : x ∈ Set.Ioo (-b) b := ⟨by linarith,hxb⟩
  have ht := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℝ) => c n * y^n)
    (g' := D) maj isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n)) bd hx' hs hx'
  have hsum := Summable.of_norm_bounded (f := fun n => D n x) maj (fun n => bd n x hx')
  have he : (∑' n, D n x) = stepSeries (diff c) x := by
    rw [hsum.tsum_eq_zero_add,show D 0 x = 0 by simp [D],zero_add]
    exact tsum_congr fun n => (hd' n x).symm
  rw [he] at ht
  exact ht

private lemma divergence {c : ℕ → ℝ} {r α : ℝ} (hr : 0 < r) (hc : ∀ n, 0 ≤ c n)
    (hs : ∀ x ∈ Set.Ico 0 r, Summable (tilt x c))
    (hm : ∀ (N : ℕ) (H : ℝ), 0 ≤ H →
      H - (2*r*H^2 + α*r^2*H^3)/(N+1:ℝ) ≤ sectionSum c r N) :
    Tendsto (stepSeries c) (𝓝[<] r) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  let H := |M| + 2
  let A := 2*r*H^2 + α*r^2*H^3
  obtain ⟨N,hN⟩ := exists_nat_gt A
  have hA : A / (N+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hM : M < sectionSum c r N := by
    refine lt_of_lt_of_le ?_ (hm N H (by unfold H; positivity))
    change M < H - A/(N+1:ℝ)
    unfold H
    linarith [le_abs_self M]
  have ht : Continuous (fun x => sectionSum c x N) := by unfold sectionSum; fun_prop
  have ht' : Tendsto (fun x => sectionSum c x N) (𝓝[<] r) (𝓝 (sectionSum c r N)) :=
    ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht'.eventually (eventually_gt_nhds hM), Ico_mem_nhdsLT hr] with x hMx hx
  exact le_trans hMx.le ((hs x hx).sum_le_tsum (range (N+1))
    fun n _ => mul_nonneg (hc n) (pow_nonneg hx.1 n))

/-- Divergence and the lower radial exponent of the susceptibility. -/
theorem markedEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hb : ∀ n : ℕ,
      let c := fun j : ℕ => (j+1:ℝ) * rooted f j
      let α := 2 * (rooted f 2 - 1)
      (n+1:ℝ) * c (n+1) ≤ 2 * convolution c c n +
        α * forward (convolution (convolution c c) c) n) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    let χ := stepSeries (fun j : ℕ => (j+1:ℝ) * rooted f j)
    Tendsto χ (𝓝[<] r) atTop ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r-x)*χ x^2*(2*α*r+δ) := by
  intro r α χ
  let c := fun j : ℕ => (j+1:ℝ) * rooted f j
  have hg : 0 < growth f := Real.exp_pos _
  have hr : 0 < r := inv_pos.mpr hg
  have ha : 0 ≤ α := by unfold α; linarith [(initialGrowth hd hf).2.2]
  have hc : ∀ n, 0 ≤ c n := positive_mark hd hf
  have hu (n : ℕ) : c n ≤ (n+1:ℝ)*growth f^n :=
    mul_le_mul_of_nonneg_left ((growthBounds hd hf).2.2.1 n).2 (by positivity)
  have hs (x : ℝ) (hx : x ∈ Set.Ico 0 r) : Summable (tilt x c) :=
    inside hg hc hu hx.1 hx.2
  have hlim : Tendsto χ (𝓝[<] r) atTop :=
    divergence (α := α) hr hc hs (markedMass hd hf hb)
  refine ⟨hlim,susceptibility (D := stepSeries (diff c)) ha hlim ?_⟩
  filter_upwards [Ico_mem_nhdsLT hr] with x hx
  refine ⟨derivative hc (hs x hx) ?_ hx.1 hx.2,
    (diff_sum (α := α) hc hb hx.1 (hs x hx)).2⟩
  exact fun y hy => (diff_sum (α := α) hc hb hy.1 (hs y hy)).1

end
end MayerRatios.Suscept
