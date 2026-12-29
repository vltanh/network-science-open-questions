module

public import RankTilt.Components
public import RankTilt.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem shifted {Ω : Type} [Fintype Ω] (F G : Ω → ℝ) (b d : ℝ)
    (h : ∀ x, F x = G x + d) (g : Ω → ℝ) : mean F b g = mean G b g := by
  unfold mean tilted partition
  simp only [h,mul_add,Real.exp_add,←sum_mul]
  simp only [mul_div_mul_right _ _ (Real.exp_pos _).ne']

private theorem double_bound (m D t : ℕ) {c a : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 2) (ha : 0 ≤ a) :
    pairError m D t (c*a) ≤ 16*pairError m D t a := by
  have hu : (c*a)^2 ≤ 4*a^2 := by
    rw [show 4*a^2=(2*a)^2 by ring]
    have := hc.1
    gcongr
    exact hc.2
  have hn : pairNoise m D (c*a) ≤ 4*pairNoise m D a := by
    unfold pairNoise
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (D:ℝ)),show (0:ℝ) ≤ 1/m by positivity,
      mul_le_mul_of_nonneg_right hc.2 ha]
  have hv : pairVariance m D (c*a) ≤ 16*pairVariance m D a := by
    unfold pairVariance
    have hp : 0 ≤ pairNoise m D (c*a) := by have := hc.1; unfold pairNoise; positivity
    calc
      _ ≤ 4*a^2*D * (4*(1+D*pairNoise m D a)) := by
        gcongr
        linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) D)]
      _ = _ := by ring
  unfold pairError
  have hh := harmonic_nonneg m 0
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ 1+harmonicTail m t^2 by positivity),
    show 0 ≤ harmonicTail m 0/t by positivity]

variable {V : Type} [Fintype V] {m ℓ t : ℕ} [Nonempty (Fin m ≃ V)]
variable {H : V → Finset V} {b c : ℝ}

omit [Nonempty (Fin m ≃ V)] in
private theorem shift_pair (h : pairModel (2*ℓ) H) (hm : 0 < m)
    (a : ℝ) (g : (Fin m ≃ V) → ℝ) :
    mean (pairExponent m H a) b g = mean (rawPairs m H a) b g := by
  let d := -a * (∑ s ∈ Ioc 0 m, m*ℓ*((s:ℝ)/m)^2/s)
  apply shifted _ _ _ d _ g
  intro π
  unfold pairExponent rawPairs d
  rw [←mul_add,←sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun s hs => by
    rw [live_pairs_expand h π hm (mem_Ioc.mp hs).2,add_div])

private theorem scaled (h : pairModel (2*ℓ) H) (hc : c ∈ Set.Icc (0:ℝ) 2)
    (hr : pairRegime m (2*ℓ) (c*((ℓ:ℝ)/m))) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Ioc 0 m) :
    let a := c*((ℓ:ℝ)/m)
    |-a * (mean (rawPairs m H a) b (pairComponent H t) / t) -
        b * (c^2 * ((ℓ:ℝ)^3/m)) * (kernel m t / t)| ≤
      32 * ((ℓ:ℝ)^2/m) * pairError m (2*ℓ) t ((ℓ:ℝ)/m) := by
  let a := c*((ℓ:ℝ)/m)
  have hm : 0 < m := by have := hr.1; omega
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp ht).1
  have hu : (t:ℝ)/m ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr (mem_Ioc.mp ht).2)
  have ha : 0 ≤ a := hr.2.2.1
  have he := pairError_nonneg m (2*ℓ) t ha
  have hd := adjacent_mean h hr hb ht
  have hs := mul_le_mul_of_nonneg_left hd (show 0 ≤ a/t by positivity)
  dsimp only
  rw [←shift_pair h hm]
  calc
    _ = a/t * |mean (pairExponent m H a) b (pairComponent H t) +
        b*a*(m*ℓ)*kernel m t| := by
      rw [← abs_of_nonneg (show 0 ≤ a/t by positivity), ← abs_mul, ← abs_neg (_*_)]
      congr 1
      dsimp [a]
      field_simp
      ring
    _ ≤ _ := hs
    _ = c * ((t:ℝ)/m) * (((ℓ:ℝ)^2/m) * pairError m (2*ℓ) t a) := by unfold a; field_simp
    _ ≤ 2 * 1 * (((ℓ:ℝ)^2/m) * (16*pairError m (2*ℓ) t ((ℓ:ℝ)/m))) := by
      have := hc.1
      gcongr
      · exact hc.2
      · exact double_bound _ _ _ hc (by positivity)
    _ = _ := by ring

/-- The log moment of the centred pair exponent is quadratic through twice the nominal tilt. -/
theorem rawPairMoment {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {c : ℝ} (h : pairModel (2*ℓ) H)
    (hc : c ∈ Set.Icc (0:ℝ) 2) (hr : pairRegime m (2*ℓ) (c*((ℓ:ℝ)/m))) :
    |Real.log ((∑ π : Fin m ≃ V, Real.exp (rawPairs m H (c*((ℓ:ℝ)/m)) π)) /
        Fintype.card (Fin m ≃ V)) -
      c^2 * ((ℓ:ℝ)^3/m) * (1-1/(m:ℝ)^2)/24| ≤
        32 * ((ℓ:ℝ)^2/m) * pairBudget m ℓ := by
  let a := c*((ℓ:ℝ)/m)
  let F := rawPairs m H a
  let v := c^2*((ℓ:ℝ)^3/m)
  rw [show c^2*((ℓ:ℝ)^3/m)*(1-1/(m:ℝ)^2)/24 =
    0 + v*((1-1/(m:ℝ)^2)/12)/2 by unfold v; ring]
  refine integrateDrift F 0 _ _ (fun b hb => ?_)
  have hd := sum_le_sum fun t ht => scaled h hc hr ⟨hb.1.le,hb.2.le⟩ (t:=t) ht
  have hi := (abs_sum_le_sum_abs _ _).trans hd
  have hk : (∑ t ∈ Ioc 0 m, kernel m t / (t:ℝ)) = (1-1/(m:ℝ)^2)/12 := by
    rw [show Ioc 0 m = Icc 1 m by ext; simp; omega]
    exact kernelSum m (by have := hr.1; omega)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,hk] at hi
  have hh : mean F b F = -a * (∑ t ∈ Ioc 0 m, mean F b (pairComponent H t) / t) := by
    change mean F b (fun π => -a * ∑ t ∈ Ioc 0 m, pairComponent H t π / t) = _
    rw [mean_scale,mean_sum]
    simp only [mean_div]
  rw [hh,zero_add,←mul_assoc b]
  exact hi.trans (mul_le_mul_of_nonneg_left (pairErrorSum m ℓ) (by positivity))

end RankTilt
