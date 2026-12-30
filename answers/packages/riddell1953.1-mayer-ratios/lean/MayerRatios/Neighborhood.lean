module

public import MayerRatios.EqualityTriangle

@[expose] public section

namespace MayerRatios.Shape

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped Pointwise
variable {d : ℕ} {f : Space d → ℝ} {i : Fin d}

lemma choose_good {s : Set (Space d)} (hs : 0 < volume s) {p : Space d → Prop}
    (hp : ∀ᵐ x ∂volume, p x) : ∃ x ∈ s, p x := by
  by_contra! hn
  exact hs.ne' (measure_mono_null (fun x hx => hn x hx) (ae_iff.mp hp))

def full (f : Space d → ℝ) (x : Space d) :=
  ∃ s ∈ 𝓝 x, ∀ᵐ y ∂volume, y ∈ s → f y = 1

def good (i : Fin d) (f : Space d → ℝ) (x : Space d) :=
  ∀ᵐ y ∂volume, y ∈ lit i f → f (x-y) = 1

lemma good_ae (i : Fin d) (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    ∀ᵐ x ∂volume, x ∈ lit i f → good i f x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (difference i hf hu)] with x hx h
  exact hx.mono fun _ hy => hy h

lemma near_zero (i : Fin d) (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    full f 0 := by
  obtain ⟨K,hK,hc,hp⟩ := (lit_meas i hf).exists_lt_isCompact (lit_pos i hf)
  let V := {u : Space d | volume ((u +ᵥ K) \ K) < volume K}
  have hv : V ∈ 𝓝 0 := eventually_nhds_zero_measure_vadd_sdiff_lt hc hc.isClosed hp.ne'
  have he := (Tree.shear_preserves.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae
    (difference i hf hu)
  refine ⟨V,hv,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod he] with u h hu'
  have ht : 0 < volume ((u +ᵥ K) ∩ K) := by
    have hl := measure_le_inter_add_sdiff volume (u +ᵥ K) K
    rw [measure_vadd] at hl
    exact pos_of_ne_zero fun hn => by rw [hn,zero_add] at hl; exact (not_lt.mpr hl) hu'
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := choose_good ht h
  obtain ⟨y,hy,rfl⟩ := hx
  change u+y ∈ lit i f → u+y-u ∈ lit i f → f ((u+y) - (u+y-u)) = 1 at hm
  have hh : u+y-u = y := add_sub_cancel_left _ _
  have h' := hm (hK hx') (by rw [hh]; exact hK hy)
  rwa [sub_sub_cancel] at h'

lemma full_near {x : Space d} (hx : full f x) : ∀ᶠ y in 𝓝 x, full f y := by
  obtain ⟨s,hs,hf⟩ := hx
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
  exact ⟨s,hy,hf⟩

lemma full_diff {x y : Space d} (hx : good i f x) (hy : full f y) (h : 0 < y i) :
    full f (x-y) := by
  obtain ⟨s,hs,ha⟩ := hy
  let e := fun u : Space d => x-u
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hm : Tendsto e (𝓝 (x-y)) (𝓝 y) := by
    have hh : Continuous e := by unfold e; fun_prop
    simpa [e] using hh.tendsto (x-y)
  have hv : ∀ᶠ z in 𝓝 y, 0 < z i := (continuous_apply i).continuousAt.eventually (lt_mem_nhds h)
  refine ⟨e ⁻¹' (s ∩ {z | 0 < z i}), hm (inter_mem hs hv),?_⟩
  filter_upwards [he.quasiMeasurePreserving.ae hx,he.quasiMeasurePreserving.ae ha] with z h₁ h₂ hz
  have h₀ : 0 < f (e z) := (h₂ hz.1).symm ▸ zero_lt_one
  simpa [e] using h₁ ⟨hz.2,h₀⟩


lemma full_step (hf : Repulsive f) (hu : rooted f 2 = 9/8) {x y : Space d}
    (hx : full f x) (hx' : 0 < x i) (hy : full f y) (hy' : 0 < y i) :
    full f (x-y) := by
  obtain ⟨s,hs,ha⟩ := hx
  have h₁ : ∀ᶠ z in 𝓝 x, 0 < z i := (continuous_apply i).continuousAt.eventually (lt_mem_nhds hx')
  have h₂ : ∀ᶠ z in 𝓝 x, full f (z-(x-y)) ∧ 0 < (z-(x-y)) i := by
    have ht : Tendsto (fun z => z-(x-y)) (𝓝 x) (𝓝 y) := by
      simpa using (show Continuous (fun z => z-(x-y)) by fun_prop).tendsto x
    exact ht.eventually ((full_near hy).and
      ((continuous_apply i).continuousAt.eventually (lt_mem_nhds hy')))
  obtain ⟨z,⟨⟨hz,hp⟩,hm,hv⟩,hl,hg⟩ := choose_good
    (volume.measure_pos_of_mem_nhds (inter_mem (inter_mem hs h₁) h₂))
    (ha.and (good_ae i hf hu))
  have hgood := hg ⟨hp,(hl hz).symm ▸ zero_lt_one⟩
  simpa only [sub_sub_cancel] using full_diff hgood hm hv

lemma full_segment (hf : Repulsive f) (hu : rooted f 2 = 9/8) {x y : Space d}
    (hx : good i f x) (hy : full f y) (hy' : 0 < y i)
    (n : ℕ) (hn : 0 < n) (hp : 0 < (x-n • y) i) : full f (x-n • y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa only [zero_add,one_smul] using full_diff hx hy hy'
    | succ n =>
      have h : 0 < (x-(n+1) • y) i := by
        rw [succ_nsmul,← sub_sub,Pi.sub_apply] at hp
        linarith
      rw [succ_nsmul,← sub_sub]
      exact full_step hf hu (ih (Nat.succ_pos _) h) h hy hy'

lemma fill (hf : Repulsive f) (hu : rooted f 2 = 9/8) {x y : Space d}
    (hx : good i f x) (hy : 0 < y i) (hlt : y i < x i) : full f y := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • (x-y)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const (x-y)
  obtain ⟨n,hn,h₀⟩ := ((h.eventually (full_near (near_zero i hf hu))).and
    (eventually_gt_atTop 0)).exists
  have he : x - n • ((n:ℝ)⁻¹ • (x-y)) = y := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,sub_sub_cancel]
  have hp : 0 < ((n:ℝ)⁻¹ • (x-y)) i := by
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    exact mul_pos (by positivity) (sub_pos.mpr hlt)
  exact he ▸ full_segment hf hu hx hn hp n h₀ (he.symm ▸ hy)

lemma ae_full {s : Set (Space d)} (hs : ∀ x ∈ s, full f x) :
    ∀ᵐ x ∂volume, x ∈ s → f x = 1 := by
  apply ae_iff.mpr
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨hx₁,_⟩ := not_imp.mp hx
  obtain ⟨U,hU,ha⟩ := hs x hx₁
  refine ⟨{y | ¬(y ∈ U → f y = 1)},?_,ae_iff.mp ha⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU] with y hy hu
  exact fun he => (not_imp.mp hy).2 (he hu)

lemma strip (hf : Repulsive f) (hu : rooted f 2 = 9/8) {x : Space d} (hx : good i f x) :
    ∀ᵐ y ∂volume, 0 < y i ∧ y i < x i → f y = 1 :=
  ae_full (s := {y | 0 < y i ∧ y i < x i}) fun _ hy => fill hf hu hx hy.1 hy.2

end
end MayerRatios.Shape
