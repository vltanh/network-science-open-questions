module

public import MayerRatios.SmoothSpaceBump

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

private def mix (u v : Jets) (t : ℝ) : Jets := (1-t) • u + t • v

private lemma mix_apply (u v : Jets) (t : ℝ) (n : ℕ) (x : ℝ) :
    mix u v t n x = (1-t)*u n x + t*v n x := rfl

private lemma mass_finite (u : Family) : Integrable (u.val 0) volume := by
  by_contra hi
  exact zero_ne_one ((integral_undef hi).symm.trans u.property.mass)

private lemma mix_density (u v : Family) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Density (mix u.val v.val t) := by
  refine ⟨fun x => ?_,fun n x hx => ?_,?_,fun n x => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (u.property.nonneg _))
      (mul_nonneg ht.1.le (v.property.nonneg _))
  · rw [mix_apply,u.property.support n x hx,v.property.support n x hx]
    ring
  · simp only [mix_apply]
    rw [integral_add ((mass_finite u).const_mul _) ((mass_finite v).const_mul _),
      integral_const_mul,integral_const_mul,u.property.mass,v.property.mass]
    ring
  exact ((u.property.slope n x).const_mul (1-t)).fun_add
    ((v.property.slope n x).const_mul t)

private lemma dense_positive : Dense {u : Family | Positive u.val} := by
  refine dense_iff_inter_open.mpr fun U ho hu => ?_
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := positiveBump
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  have hc : Continuous (mix u.val v.val) := by unfold mix; fun_prop
  have hm : mix u.val v.val 0 ∈ V := by
    simp only [mix,sub_zero,one_smul,zero_smul,add_zero]
    exact hu
  have hg := (hc.tendsto 0).eventually (hV.eventually_mem hm)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,hg⟩ := (ht.and (hg.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨mix u.val v.val t,mix_density u v ht⟩,hg,fun x hx => ?_⟩
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.2.le) (u.property.nonneg _)) (mul_pos ht.1 (hv x hx))

private lemma open_positive {K : Set ℝ} (hk : IsCompact K) :
    IsOpen {u : Family | ∀ x ∈ K, 0 < u.val 0 x} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have hc : Continuous (fun p : Family × ℝ => p.1.val 0 p.2) :=
    ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)).eval continuous_snd
  refine hk.eventually_forall_of_forall_eventually
    (P := fun v : Family => fun x => 0 < v.val 0 x) ?_
  exact fun x hx => (hc.tendsto (u,x)).eventually (lt_mem_nhds (hu x hx))

/-- Strict positivity in the interior is residual in the density space. -/
theorem typicalPositive : ∀ᶠ u : Family in residual _, Positive u.val := by
  let K := fun n : ℕ => Set.Icc (1 + 1/((n:ℝ)+1)) (2 - 1/((n:ℝ)+1))
  have hp : ∀ᶠ u : Family in residual _, ∀ n : ℕ, ∀ x ∈ K n, 0 < u.val 0 x := by
    refine eventually_countable_forall.mpr fun n => ?_
    refine residual_of_dense_open (open_positive isCompact_Icc) (dense_positive.mono ?_)
    intro u hu x hx
    have hn : 0 < 1/((n:ℝ)+1) := by positivity
    exact hu x ⟨(lt_add_of_pos_right 1 hn).trans_le hx.1,
      hx.2.trans_lt (sub_lt_self 2 hn)⟩
  filter_upwards [hp] with u hu x hx
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt
    (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  exact hu n x ⟨by linarith only [(lt_min_iff.mp hn).1],by linarith only [(lt_min_iff.mp hn).2]⟩

end
end MayerRatios.Sector.Smooth
