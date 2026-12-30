module

public import MayerRatios.TestRates
public import MayerRatios.Initial

@[expose] public section

namespace MayerRatios.Cycle

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Test MayerRatios.Tree ShiftRoot

variable {d : ℕ} {f : Space d → ℝ}

lemma path (hf : Repulsive f) (x : Fin 2 → Space d) :
    f (x 0) * f (x 1 - x 0) ≤ kernel f (fun _ => 1) x := by
  have := prioritiesProbability (Fin 2)
  obtain ⟨p,hp⟩ := (prioritiesInjective (Fin 2)).exists
  rw [identity hf _ p hp]
  refine le_trans (b := atPositions (twoPath 0) f (fun _ => 1) (x,p)) ?_
    (single_le_sum (f := fun t => atPositions t f (fun _ => 1) (x,p)) ?_ (mem_univ (twoPath 0)))
  · simp [atPositions,tested,Tree.weight,pair,Fin.prod_univ_two,increments,twoPath,pinned,tag]
  intro t _
  exact mul_nonneg (prod_nonneg fun i _ => hf.nonneg _) (bounded t hf unit_gate _).1

lemma star (hf : Repulsive f) (x : Fin 2 → Space d) :
    f (x 0) * f (x 1) ≤ kernel f (fun _ => 1) x := by
  let y := reroot (some 0) d x
  have h := path hf y
  let : DecidableEq (Fin 2) := fun _ _ => Classical.propDecidable _
  have h₀ : y 0 = -x 0 := by
    change pinned y (some 0) = _
    rw [show y = reroot (some 0) d x by rfl,pinned_reroot,Equiv.swap_apply_right]
    simp [pinned]
  have h₁ : y 1 = x 1 - x 0 := by
    change pinned y (some 1) = _
    rw [show y = reroot (some 0) d x by rfl,pinned_reroot,Equiv.swap_apply_of_ne_of_ne
      (by simp) (show (some (1 : Fin 2)) ≠ some 0 by simp)]
    rfl
  rw [h₁,h₀,hf.even,sub_neg_eq_add,sub_add_cancel,constant,kernel_swap hf] at h
  rw [constant]
  exact h

def cover (f : Space d → ℝ) (x : Fin 2 → Space d) (a : Space d) :=
  f (x 0 + a) * f (x 1 + a)

lemma loss_at (hf : Repulsive f) (x : Fin 2 → Space d) (a : Space d) :
    hit f (fun _ => 1) (translate x a) + cover f x a ≤
      ∑ j, f (translate x a j) := by
  simp only [hit,Fintype.prod_option,Fintype.sum_option,Fin.prod_univ_two,Fin.sum_univ_two,
    mul_one,translate,pinned,Option.elim_none,Option.elim_some,zero_add,cover]
  have h₀ := hf.nonneg a
  have h₁ := hf.nonneg (x 0 + a)
  have h₂ := hf.nonneg (x 1 + a)
  have h₃ := hf.le_one (x 0 + a)
  linarith only [mul_nonneg h₀ h₁,mul_nonneg (mul_nonneg h₀ h₂) (sub_nonneg.mpr h₃)]


lemma cover_int (hf : Repulsive f) (x : Fin 2 → Space d) :
    Integrable (cover f x) volume := by
  refine (hf.integrable.comp_add_left (x 0)).mono_nonneg
    (((hf.meas.comp (measurable_const.add measurable_id)).mul
      (hf.meas.comp (measurable_const.add measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun a => mul_nonneg (hf.nonneg _) (hf.nonneg _))
    (Eventually.of_forall fun a => mul_le_of_le_one_right (hf.nonneg _) (hf.le_one _))

lemma hit_union (hf : Repulsive f) (x : Fin 2 → Space d) :
    (∫ a, hit f (fun _ => 1) (translate x a)) + (∫ a, cover f x a) ≤ 3 * mass f := by
  have hc := cover_int hf x
  have hi := (hit_int hf unit_gate x).1
  have hs (j : Option (Fin 2)) := hf.integrable.comp_add_left (pinned x j)
  rw [← integral_add hi hc]
  refine (integral_mono (hi.add hc) (integrable_finsetSum univ (fun j _ => hs j))
    (loss_at hf x)).trans ?_
  rw [integral_finsetSum _ (fun j _ => hs j)]
  norm_num [integral_add_left_eq_self,mass]

lemma hit_ae (hf : Repulsive f) (x : Fin 2 → Space d)
    (h : transMass f (fun _ => 1) x = kernel f (fun _ => 1) x * (3 * mass f)) :
    ∀ᵐ a ∂volume, f (x 0) * f (x 1) * cover f x a = 0 := by
  have hp := star hf x
  rcases eq_or_lt_of_le (mul_nonneg (hf.nonneg (x 0)) (hf.nonneg (x 1))) with hz|hz
  · exact Eventually.of_forall fun a => by rw [←hz,zero_mul]
  have he := mul_left_cancel₀ (hz.trans_le hp).ne' h
  have hc := cover_int hf x
  have hn : 0 ≤ cover f x := fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)
  have he' := hit_union hf x
  rw [he] at he'
  have ha := (integral_eq_zero_iff_of_nonneg hn hc).mp
    (le_antisymm (by linarith) (integral_nonneg hn))
  filter_upwards [ha] with a ha
  rw [ha,Pi.zero_apply,mul_zero]

lemma ae_zero (hf : Repulsive f)
    (h : ∀ᵐ x : Fin 2 → Space d ∂volume, ∀ᵐ a ∂volume,
      f (x 0) * f (x 1) * cover f x a = 0) :
    f =ᵐ[volume] 0 := by
  let P := fun (z : (Fin 2 → Space d) × Space d) =>
    f (z.1 0) * f (z.1 1) * cover f z.1 z.2 = 0
  have hm : MeasurableSet {z | P z} := by
    have h₀ : Measurable (fun z : (Fin 2 → Space d) × Space d => z.1 0) :=
      (measurable_pi_apply _).comp measurable_fst
    have h₁ : Measurable (fun z : (Fin 2 → Space d) × Space d => z.1 1) :=
      (measurable_pi_apply _).comp measurable_fst
    exact measurableSet_eq_fun (((hf.meas.comp h₀).mul (hf.meas.comp h₁)).mul
      ((hf.meas.comp (h₀.add measurable_snd)).mul (hf.meas.comp (h₁.add measurable_snd))))
      measurable_const
  have h' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hm).mpr h)
  have hc : ∀ᵐ a : Space d ∂volume, ∀ᵐ x : Space d ∂volume, f x * f (x+a) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod h'] with a ha
    have he := (measurePreserving_finTwoArrow (volume : Measure (Space d))).symm
    have hh : ∀ᵐ x : Space d × Space d ∂volume.prod volume,
        f x.1 * f x.2 * (f (x.1 + a) * f (x.2 + a)) = 0 :=
      he.quasiMeasurePreserving.ae ha
    have hz := Measure.ae_ae_of_ae_prod hh
    by_contra hne
    obtain ⟨x,hx,hp⟩ := ((not_eventually.mp hne).and_eventually hz).exists
    obtain ⟨y,hy,hy'⟩ := ((not_eventually.mp hne).and_eventually hp).exists
    exact (mul_ne_zero hx hy) (by linarith only [hy'])
  have hh : ∀ᵐ z : Space d × Space d ∂volume.prod volume, f z.2 * f (z.2+z.1) = 0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((hf.meas.comp measurable_snd).mul
        (hf.meas.comp (measurable_snd.add measurable_fst))) measurable_const)).mpr hc
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)] with x hx
  have h₁ : (∫ a, f x * f (x+a)) = 0 :=
    (integral_congr_ae (f := fun a => f x * f (x+a)) (g := fun _ => 0) hx).trans (integral_zero _ _)
  rw [integral_const_mul,integral_add_left_eq_self] at h₁
  exact (mul_eq_zero.mp h₁).resolve_right hf.pos.ne'


lemma log_bound (hf : Repulsive f) (n : ℕ) :
    Test.rate f (fun _ => 1) n ≤ (n+1:ℝ)*rooted f n ∧
    (Test.rate f (fun _ => 1) n = (n+1:ℝ)*rooted f n →
      ∀ᵐ x : Fin n → Space d ∂volume,
        transMass f (fun _ => 1) x =
          kernel f (fun _ => 1) x * ((n+1:ℝ)*mass f)) := by
  obtain ⟨ha,ea⟩ := integral_block (Fin n) hf unit_gate
  let b := (n+1:ℝ)*mass f
  have hb := (kernel_integral (Fin n) hf unit_gate).1.mul_const b
  let A := transMass (ι := Fin n) f (fun _ => 1)
  let B := fun x : Fin n → Space d => kernel f (fun _ => 1) x * b
  let c := mass f ^ (n+1) * n.factorial
  have hm : 0 < mass f := hf.pos
  have hp : 0 < c := by unfold c; positivity
  have hn (x) : A x ≤ B x := by
    apply mul_le_mul_of_nonneg_left _ (positive hf unit_gate x)
    simpa [b] using (hit_int hf unit_gate x).2
  have he : (∫ x, B x) = (n+1:ℝ)*rooted f n * c := by
    unfold B b c
    simp only [integral_mul_const,norm_kernel (Fin n) hf unit_gate,gated_one,
      Fintype.card_fin,pow_succ]
    ring
  have he' : (∫ x, A x) = Test.rate f (fun _ => 1) n * c := by
    rw [Test.rate,ea]
    exact (div_mul_cancel₀ _ hp.ne').symm
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [← he',← he]
    exact integral_mono ha hb hn
  intro h
  have hz : (∫ x, (B - A) x) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (show Integrable B volume from hb) (show Integrable A volume from ha),he,he',h,sub_self]
  have hf' := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ B - A from sub_nonneg.mpr hn) (hb.sub ha)).mp hz
  filter_upwards [hf'] with x hx
  exact (sub_eq_zero.mp hx).symm

end
end MayerRatios.Cycle

namespace MayerRatios

open MeasureTheory Test MayerRatios.Cycle

/-- The loss in the logarithmic coefficients is strict at order three. -/
theorem logLoss {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ L : ℕ → ℝ, LogRates (rooted f) L ∧
    (∀ n, 0 ≤ L n ∧ L n ≤ (n+1:ℝ)*rooted f n) ∧ L 2 < 3*rooted f 2 := by
  refine ⟨Test.rate f (fun _ => 1),?_,
    fun n => ⟨rate_nonneg hf unit_gate n,(log_bound hf n).1⟩,?_⟩
  · rw [← gated_one]
    exact rates hf unit_gate
  have hh := log_bound hf 2
  norm_num at hh
  refine lt_of_le_of_ne hh.1 fun he => ?_
  have hz := ae_zero hf (by
    filter_upwards [hh.2 he] with x hx using hit_ae hf x hx)
  exact hf.pos.ne' ((integral_congr_ae hz).trans (integral_zero _ _))

end MayerRatios
