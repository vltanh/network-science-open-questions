module

public import RankTilt.SignedDrift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t : ℕ} {H : V → Finset V}
variable {a b w δ : ℝ} {e i f j : V} {U : Finset V}
variable {g : (Fin m ≃ V) → ℝ}

theorem harmonic_one {m : ℕ} (hm : 0 < m) : 1 ≤ harmonicTail m 0 := by
  have h : 1 ∈ Ioc 0 m := mem_Ioc.mpr ⟨by decide,hm⟩
  simpa [harmonicTail] using single_le_sum (f:=fun r : ℕ => 1 / (r:ℝ)) (fun _ _ => by positivity) h

theorem regime_small (hr : pairRegime m D a) : a ≤ 1 ∧ a * D ≤ 1 := by
  have hm : 0 < m := by have := hr.1; omega
  have hd : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hr.2.1
  have ha := hr.2.2.1
  have hu := le_mul_of_one_le_right (show 0 ≤ a * (D:ℝ) by positivity) (harmonic_one hm)
  have ht := le_mul_of_one_le_right ha hd
  constructor <;> linarith [hr.2.2.2]

theorem kernel_upper (hm : 0 < m) (ht : t ≤ m) :
    0 ≤ kernel m t ∧ kernel m t ≤ ((t:ℝ)/m)^2 * harmonicTail m 0 := by
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  unfold kernel harmonicTail
  rw [mul_sum,show Icc 1 m = Ioc 0 m by ext; simp; omega]
  refine sum_le_sum (fun s hs => ?_)
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (covariance_bounds hm (mem_Ioc.mp hs).2 ht).1
    (covariance_bounds hm (mem_Ioc.mp hs).2 ht).2 2) (by positivity)

variable [Nonempty (Fin m ≃ V)]

/-- A spectator test whose uniform mixed kernel has known leading coefficient. -/
structure Spectator (H : V → Finset V) (a b : ℝ) (U : Finset V) (t : ℕ)
    (w δ : ℝ) (g : (Fin m ≃ V) → ℝ) : Prop where
  card : U.card ≤ 1
  support : rankSupport U g
  envelope : Envelope (pairExponent m H a) b t (7*w) g
  coeff : |δ| ≤ w
  estimate : ∀ e i f j, FreeSwaps U e i f j → ∀ s ≤ m,
    |mean (pairExponent m H a) 0 (fun π => (g π * signedTest e i f j t π) *
        signedTest e i f j s π) - 4*δ*covariance m s t^2| ≤ 1000*((t:ℝ)/m)*w/m

theorem constant_spectator (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ≤ m) :
    Spectator (m:=m) H a b ∅ t 1 1 (fun _ => 1) := by
  refine ⟨by simp, fun _ _ _ => rfl, (envelope_one h hr hb t).mono (by norm_num),
    by norm_num,?_⟩
  intro e i f j hs s hs'
  simp only [one_mul,mul_one]
  have hm : 0 < m := by have := hr.1; omega
  apply (uniformKernel _ hm s t hs' ht e i f j hs.ei hs.fj hs.ef hs.ej hs.if' hs.ij).trans
  gcongr
  norm_num

theorem centred_spectator (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ≤ m) (k : V) :
    Spectator (m:=m) H a b {k} t ((t:ℝ)/m) 0 (fun π => centredSite π t k) := by
  refine ⟨by simp, ?_, envelope_center h hr hb ht k,by rw [abs_zero]; positivity,?_⟩
  · intro π ρ hh
    simp only [centredSite,present,hh k (mem_singleton_self _)]
  intro e i f j hs s hs'
  let F := pairExponent m H a
  let S := moving e i f j
  let G := fun π : Fin m ≃ V => signedTest e i f j t π * signedTest e i f j s π
  have hG : rankSupport S G := (support_test t (by simp [S,moving]) (by simp [S,moving])
    (by simp [S,moving]) (by simp [S,moving])).mul
      (support_test s (by simp [S,moving]) (by simp [S,moving]) (by simp [S,moving]) (by simp [S,moving]))
  have hm : 0 < m := by have := hr.1; omega
  have he := uniform_exterior F hm ht hG (show k ∉ S by
    intro hk; exact moving_disjoint hs k hk (mem_singleton_self _))
  have hb₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hn := (envelope_test (envelope_one h hr hb₀ t) h hr hb₀ (by simp) ht
    (fun _ _ _ => rfl) hs).first
  simp only [one_mul,mul_one] at hn
  have hl : mean F 0 (fun π => |G π|) ≤ 144 * ((t:ℝ)/m)^2 := by
    refine le_trans (mean_mono _ _ ?_) hn
    intro π
    unfold G
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (signed_le _ _ _ _ _ _)
  have hh (π : Fin m ≃ V) :
      centredSite π t k * signedTest e i f j t π * signedTest e i f j s π =
      G π * present π t k - G π * ((t:ℝ)/m) := by
    unfold G centredSite
    ring
  simp only [hh,mean_sub,mean_mul,mul_zero,zero_mul,sub_zero]
  apply he.trans
  have hc : (S.card:ℝ) ≤ 4 := by exact_mod_cast moving_size e i f j
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  nlinarith [sq_nonneg ((t:ℝ)/m)]

omit [Nonempty (Fin m ≃ V)] in
theorem Spectator.kernel_mean (hg : Spectator H a b U t w δ g) (hs : FreeSwaps U e i f j) :
    let F := pairExponent m H a
    let B := fun π => g π * signedTest e i f j t π
    |mean F 0 (fun π => B π * rankKernel e i f j π) - 4*δ*kernel m t| ≤
      1000*((t:ℝ)/m)*w/m * harmonicTail m 0 := by
  let F := pairExponent m H a
  let B := fun π => g π * signedTest e i f j t π
  let Y := fun s π => B π * signedTest e i f j s π
  have hk (π) : B π * rankKernel e i f j π =
      ∑ s ∈ Ioc 0 m, Y s π / s := by
    simp only [rankKernel,Y,mul_sum,mul_div_assoc]
  change |mean F 0 (fun π => B π * rankKernel e i f j π) - _| ≤ _
  simp only [hk,mean_sum,mean_div,kernel,show Icc 1 m = Ioc 0 m by ext; simp; omega]
  rw [harmonicTail,mul_sum,mul_sum (Ioc 0 m) _ (1000 * ((t:ℝ)/m) * w / m),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun s hs' => ?_)
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s),
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (hg.estimate _ _ _ _ hs s (mem_Ioc.mp hs').2) (by positivity)


def momentScale (m D t : ℕ) (a w : ℝ) : ℝ :=
  ((t:ℝ)/m)^2 * w * (pairVariance m D a * costScale m t + harmonicTail m 0 / t)

theorem scale_harmonic {m t : ℕ} (ht : 0 < t) (D : ℕ) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    (t:ℝ)/m * w/m * harmonicTail m 0 ≤ momentScale m D t a w := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hv := pairVariance_nonneg m D ha
  have hs := costScale_nonneg m t
  unfold momentScale
  rw [mul_add]
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_of_eq
  rw [div_pow]
  simp only [div_eq_mul_inv]
  calc
    _ = (t:ℝ) * (t:ℝ)⁻¹ * ((t:ℝ) * (m:ℝ)⁻¹ * w * (m:ℝ)⁻¹ * harmonicTail m 0) := by
      rw [mul_inv_cancel₀ ht'.ne',one_mul]
    _ = _ := by ring

theorem Spectator.signed_mean (hg : Spectator H a b U t w δ g)
    (h : pairModel D H) (hr : pairRegime m D a) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Ioc 0 m) (hs : FreeSwaps U e i f j) :
    let F := pairExponent m H a
    let B := fun π => g π * signedTest e i f j t π
    |mean F b B + b*a*crossSign H e i f j * δ * kernel m t| ≤
      1000000000000 * momentScale m D t a w := by
  let F := pairExponent m H a
  let B := fun π => g π * signedTest e i f j t π
  let X := mean F 0 (fun π => B π * rankKernel e i f j π)
  let u := b*a*crossSign H e i f j
  let R := momentScale m D t a w
  have hw := (abs_nonneg _).trans hg.coeff
  have ha := hr.2.2.1
  have hv := pairVariance_nonneg m D ha
  have hc := costScale_nonneg m t
  have hl := harmonic_nonneg m 0
  have hu : |u/4| ≤ 1 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    exact (div_le_one (by norm_num)).mpr ((multiplied_sign hb ha _ _ _ _ _).trans
      (by linarith [(regime_small hr).1]))
  have hR : 0 ≤ R := by unfold R momentScale; positivity
  have hX : |u/4 * (X - 4*δ*kernel m t)| ≤ 1000 * R := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    apply (hg.kernel_mean hs).trans
    linear_combination 1000 * scale_harmonic (mem_Ioc.mp ht).1 D ha hw
  have hY : |mean F b B + u/4 * X| ≤ 700000000000 * R := by
    apply (signed_drift h hr hb (mem_Ioc.mp ht).2 hg.support hg.card hs hg.envelope).trans
    unfold R momentScale
    rw [mul_add, mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  change |mean F b B + u*δ*kernel m t| ≤ _
  rw [show mean F b B + u*δ*kernel m t = mean F b B + u/4*X - u/4*(X-4*δ*kernel m t) by ring]
  exact (abs_sub _ _).trans ((add_le_add hY hX).trans (by change _ ≤ _ * R; linarith))


end RankTilt
