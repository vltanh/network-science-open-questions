module

public import MayerRatios.Intensity
public import MayerRatios.CycleMixed
public import MayerRatios.SoftenCoefficient

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open CycleMixed
variable {d k : ℕ} {f : Space d → ℝ}

private lemma marginal (hf : Repulsive f) (g : Space d → ℝ) :
    (∫ w, g w.1 ∂draw f) = (∫ x, f x * g x) / mass f := by
  simpa only [zero_add,sub_zero] using displacement hf 0 g

private lemma two_steps (hf : Repulsive f) (v : Space d) :
    (∫ u, ∫ w, f (u.1 + v - w.1) ∂draw f ∂draw f) ≤ Real.sqrt (energy f / mass f ^ 3) := by
  have hp : 0 < mass f := hf.pos
  have he := energyPos hf
  have hw (x : Space d) : (∫ w, f (x-w.1) ∂draw f) = overlap f f x / mass f := by
    rw [marginal hf (fun w => f (x-w)),← integral_neg_eq_self (fun w => f w*f (x-w)) volume]
    simp only [hf.even,sub_neg_eq_add,overlap,add_comm x]
  simp_rw [hw]
  let g := fun u => overlap f f (u+v)
  change (∫ u, g u.1 / mass f ∂draw f) ≤ _
  rw [integral_div,marginal hf g,div_div,div_le_iff₀ (by positivity)]
  obtain ⟨hi,hb⟩ := bounded_square hf.integrable hf.nonneg hf.le_one
  rw [one_mul] at hb
  have hg := (overlap_square hf hf).1.comp_add_right v
  have h := square_bound hf.meas ((overlap_meas hf hf).comp (measurable_id.add_const v))
    hf.nonneg (fun _ => overlap_nonneg hf hf _) hi hg
  refine le_trans h ?_
  change Real.sqrt ((∫ x, f x^2) * (∫ x, overlap f f (x+v)^2)) ≤ _
  rw [integral_add_right_eq_self (fun x => overlap f f x ^ 2)]
  change Real.sqrt ((∫ x, f x^2) * energy f) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) he.le),
    mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right hb he.le).trans_eq ?_
  change mass f * energy f = _
  field_simp

variable {ι : Type}

private lemma point_agrees (t : Tree ι) (i j : ι) {z w : ι → Draw d}
    (hz : ∀ l, l ≠ i → l ≠ j → z l = w l)
    (v : Option ι) (hi : t.level v ≤ t.depth i) (hj : t.level v ≤ t.depth j)
    (hvi : v ≠ some i) (hvj : v ≠ some j) :
    t.point z v = t.point w v := by
  suffices h : ∀ n, n ≤ t.depth i → n ≤ t.depth j → ∀ a, t.level a = n →
      a ≠ some i → a ≠ some j → t.point z a = t.point w a from h _ hi hj v rfl hvi hvj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro hi' hj' (_|l) hl hli hlj
    · rfl
    rw [level_some,t.level_step l] at hl
    have hne (k : ι) (hk : n ≤ t.depth k) : t.parent l ≠ some k := by
      intro heq
      rw [heq,level_some] at hl
      omega
    rw [point_step,point_step,hz l (by simpa using hli) (by simpa using hlj),
      ih _ (by omega) (by omega) (by omega) _ rfl (hne _ hi') (hne _ hj')]

private lemma chord_formula (t : Tree ι) {i j : ι}
    (hlo : t.depth j ≤ t.depth i) (hhi : t.depth i ≤ t.depth j + 1)
    (hn : t.parent i ≠ some j) {z w : ι → Draw d}
    (hz : ∀ l, l ≠ i → l ≠ j → z l = w l) :
    t.point z (some i) - t.point z (some j) =
      (z i).1 + (t.point w (t.parent i) - t.point w (t.parent j)) - (z j).1 := by
  have ha := t.level_step i
  have hb := t.level_step j
  have hn' (a : Option ι) (l : ι) (h : t.level a < t.depth l) : a ≠ some l := by
    rintro rfl
    exact (lt_irrefl _ h)
  rw [point_step,point_step,
    point_agrees t i j hz (t.parent i) (by omega) (by omega) (hn' _ _ (by omega)) hn,
    point_agrees t i j hz (t.parent j) (by omega) (by omega)
      (hn' _ _ (by omega)) (hn' _ _ (by omega))]
  abel


private lemma pair_chord (hf : Repulsive f) (t : Tree (Fin (k+2)))
    (i j : Fin (k+2)) (hij : i ≠ j)
    (hlo : t.depth j ≤ t.depth i) (hhi : t.depth i ≤ t.depth j + 1)
    (hn : t.parent i ≠ some j) :
    (∫ z, f (t.point z (some i) - t.point z (some j)) ∂sample (Fin (k+2)) f) ≤
      Real.sqrt (energy f / mass f ^ 3) := by
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hij
  let G := fun z => f (t.point z (some i) - t.point z (some j))
  have := draw_prob hf
  have := sample_prob (Fin (k+2)) hf
  have := sample_prob (Fin (k+1)) hf
  have := sample_prob (Fin k) hf
  let J := (MeasurableEquiv.piFinSuccAbove (fun _ => Draw d) j).symm
  let I := (MeasurableEquiv.piFinSuccAbove (fun _ => Draw d) a).symm
  have hj : MeasurePreserving J ((draw f).prod (sample (Fin (k+1)) f)) (sample (Fin (k+2)) f) :=
    (measurePreserving_piFinSuccAbove (fun _ => draw f) j).symm
  have hi : MeasurePreserving I ((draw f).prod (sample (Fin k) f)) (sample (Fin (k+1)) f) :=
    (measurePreserving_piFinSuccAbove (fun _ => draw f) a).symm
  have hg : Integrable G (sample (Fin (k+2)) f) := unit_int
    (hf.meas.comp ((t.point_meas _).sub (t.point_meas _))) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩)
  let H := fun x => ∫ w, G (J (w,x)) ∂draw f
  have hg' := hj.integrable_comp_of_integrable hg
  have hh : Integrable H (sample (Fin (k+1)) f) := hg'.integral_prod_right
  have hh' := hi.integrable_comp_of_integrable hh
  change (∫ z, G z ∂sample (Fin (k+2)) f) ≤ _
  erw [← hj.integral_comp' G,integral_prod_symm _ hg']
  change (∫ x, H x ∂sample (Fin (k+1)) f) ≤ _
  erw [← hi.integral_comp' H,integral_prod_symm _ hh']
  refine (integral_mono hh'.integral_prod_right
    (integrable_const (Real.sqrt (energy f / mass f ^ 3))) (fun x => ?_)).trans (by simp)
  let fill := fun u w : Draw d => J (w,I (u,x))
  let base := fill 0 0
  have hu (u w : Draw d) : fill u w i = u := by
    rw [← ha]
    change (j.insertNth (α := fun _ => Draw d) w
      (a.insertNth (α := fun _ => Draw d) u x)) (j.succAbove a) = _
    simp
  have hw (u w : Draw d) : fill u w j = w :=
    Fin.insertNth_apply_same (α := fun _ => Draw d) j w (I (u,x))
  have hz (u w : Draw d) (l) (hli : l ≠ i) (hlj : l ≠ j) : fill u w l = base l := by
    obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hlj
    have hr : r ≠ a := by rintro rfl; exact hli ha
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hr
    change (j.insertNth (α := fun _ => Draw d) w
      (a.insertNth (α := fun _ => Draw d) u x)) _ =
      (j.insertNth (α := fun _ => Draw d) 0 (a.insertNth (α := fun _ => Draw d) 0 x)) _
    simp
  let v := t.point base (t.parent i) - t.point base (t.parent j)
  have he (u w : Draw d) : G (fill u w) = f (u.1 + v - w.1) := by
    unfold G
    rw [chord_formula t hlo hhi hn (hz u w),hu,hw]
  change (∫ u, ∫ w, G (fill u w) ∂draw f ∂draw f) ≤ _
  simp_rw [he]
  exact two_steps hf v

/-- A single ordered pair can suppress at most a square root of the normalized
four-cycle integral in expectation. -/
lemma pair_loss (hf : Repulsive f) (t : Tree (Fin k)) (i j : Fin k) :
    (∫ z, 1 - t.pair f z i j ∂sample (Fin k) f) ≤ Real.sqrt (energy f / mass f ^ 3) := by
  have := sample_prob (Fin k) hf
  have claim : ∀ᵐ z ∂sample (Fin k) f,
      1 - t.pair f z i j ≠ 0 →
      i ≠ j ∧ t.depth j ≤ t.depth i ∧ t.depth i ≤ t.depth j+1 ∧ t.parent i ≠ some j := by
    filter_upwards [Soft.injective_priority hf] with z hz
    have hne : ¬(i ≠ j ∧ t.depth i = t.depth j ∧ (z i).2 = (z j).2) :=
      fun h => h.1 (hz h.2.2)
    rw [pair,ite_eq_right hne]
    split
    · rename_i h
      intro _
      rcases h with ⟨he,ht⟩|⟨he,ht⟩
      · refine ⟨ne_of_apply_ne (fun l => (z l).2) ht.ne,by omega,by omega,?_⟩
        intro hp
        have hh := t.level_step i
        rw [hp,level_some] at hh
        omega
      refine ⟨by rintro rfl; omega,by omega,by omega,?_⟩
      intro hp
      simp [tag,hp] at ht
    simp
  by_cases hc : i ≠ j ∧ t.depth j ≤ t.depth i ∧ t.depth i ≤ t.depth j+1 ∧ t.parent i ≠ some j
  · obtain ⟨hj,ha,hb,hn⟩ := hc
    match k with
    | 0 => exact Fin.elim0 i
    | 1 => exact (hj (Subsingleton.elim i j)).elim
    | k+2 =>
      have hg : Integrable (fun z => f (t.point z (some i) - t.point z (some j)))
          (sample (Fin (k+2)) f) := unit_int
        (hf.meas.comp ((t.point_meas _).sub (t.point_meas _))) (fun _ => ⟨hf.nonneg _,hf.le_one _⟩)
      refine le_trans (integral_mono_ae ((integrable_const 1).sub
        (unit_int (t.pair_meas hf i j) (fun z => t.pair_range hf z i j))) hg ?_)
        (pair_chord hf t i j hj ha hb hn)
      filter_upwards [Soft.injective_priority hf] with z hz
      have hne : ¬(i ≠ j ∧ t.depth i = t.depth j ∧ (z i).2 = (z j).2) :=
        fun h => h.1 (hz h.2.2)
      simp only [pair,ite_eq_right hne]
      split
      · linarith
      rw [sub_self]
      exact hf.nonneg _
  have h : (fun z => 1 - t.pair f z i j) =ᵐ[sample (Fin k) f] (fun _ => 0) :=
    claim.mono (fun _ he => by_contra fun hx => hc (he hx))
  rw [integral_congr_ae h,integral_zero]
  positivity

end
end MayerRatios.Tree
