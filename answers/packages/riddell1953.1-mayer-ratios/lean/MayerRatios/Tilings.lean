module

public import MayerRatios.LogConvex

@[expose] public section

namespace MayerRatios.Physical

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {D E : Set (Space d)}

def Unions (f : Space d → ℝ) :=
  ∀ {D E : Set (Space d)}, MeasurableSet D → MeasurableSet E →
  volume D ≠ ⊤ → volume E ≠ ⊤ → ∀ t : ℝ,
    realPartition f (D ∪ E) t ≤ realPartition f D t * realPartition f E t

def shift (D : Set (Space d)) (a : Space d) := (fun x => -a + x) ⁻¹' D

lemma shifted (f : Space d → ℝ) (D : Set (Space d)) (a : Space d) (t : ℝ) :
    logPartition f (shift D a) t = logPartition f D t := by
  have h (n) : gasCoeff f (shift D a) n = gasCoeff f D n := by
    unfold gasCoeff
    congr 1
    rw [← integral_add_left_eq_self
      (fun x : Fin n → Space d => inside D x * boltzmann f x) (fun _ => -a)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    simp only [boltzmann,Pi.add_apply,add_sub_add_left_eq_sub]
  simp only [logPartition,realPartition,h]

lemma copies (hf : Repulsive f) (hU : Unions f) (hD : MeasurableSet D)
    (hV : volume D ≠ ⊤) (t : ℝ) {ι : Type} (s : Finset ι) (v : ι → Space d) :
    let B := ⋃ j ∈ s, shift D (v j)
    MeasurableSet B ∧ volume B ≠ ⊤ ∧ logPartition f B t ≤ s.card * logPartition f D t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,card_empty,
      Nat.cast_zero,zero_mul]
    exact ⟨MeasurableSet.empty,by simp,by simpa using
      (log_bounds hf MeasurableSet.empty (by simp) t).2⟩
  | @insert i s hi ih =>
    intro B
    obtain ⟨hS,hW,hc⟩ := ih
    have he : MeasurableSet (shift D (v i)) :=
      hD.preimage (measurable_const.add measurable_id)
    have hv : volume (shift D (v i)) ≠ ⊤ := by
      rwa [shift,measure_preimage_add]
    dsimp [B]
    rw [Finset.set_biUnion_insert]
    have hb := (measure_union_lt_top (lt_top_iff_ne_top.mpr hv)
      (lt_top_iff_ne_top.mpr hW)).ne
    refine ⟨he.union hS,hb,?_⟩
    have h := Real.log_le_log (positive hf (he.union hS) hb t) (hU he hS hv hW t)
    rw [Real.log_mul (positive hf he hv t).ne' (positive hf hS hW t).ne'] at h
    refine h.trans ?_
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add hc (shifted f D (v i) t).le

def corner (L : ℕ) {m : ℕ} (p : Fin d → Fin m) : Space d := fun j => (p j).val * (L:ℝ)

lemma cover (N L : ℕ) (hL : 0 < L) :
    cube d N ⊆ ⋃ p ∈ (univ : Finset (Fin d → Fin (⌊(N:ℝ)/L⌋₊+1))),
      shift (cube d L) (corner L p) := by
  rintro x ⟨h₀,h₁⟩
  have hl : 0 < (L:ℝ) := by positivity
  let p : Fin d → Fin (⌊(N:ℝ)/L⌋₊+1) := fun j =>
    ⟨⌊x j / L⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (h₁ j) hl.le))⟩
  refine Set.mem_iUnion₂.mpr ⟨p,mem_univ _,?_⟩
  constructor
  · intro i
    change 0 ≤ -((⌊x i / L⌋₊:ℝ)*L) + x i
    have : 0 ≤ x i := h₀ i
    linarith only [(le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg this hl.le))]
  intro i
  change -((⌊x i / L⌋₊:ℝ)*L) + x i ≤ L
  linarith only [(div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (x i / L))]


lemma comparison (hf : Repulsive f) (hU : Unions f) (t : ℝ) (N L : ℕ) (hN : 0 < N)
    (hL : 0 < L) :
    boxPressure f N t ≤ (1 + (L:ℝ)/N)^d * boxPressure f L t := by
  obtain ⟨hm,hv,h⟩ := copies hf hU (D := cube d L) measurableSet_Icc (Box.cubeFinite _ _) t
    (univ : Finset (Fin d → Fin (⌊(N:ℝ)/L⌋₊+1))) (corner L)
  have hle := (log_mono hf (D := cube d N) measurableSet_Icc hm
    (Box.cubeFinite d N) hv (cover N L hL) t).trans h
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hle
  have h₁ := (log_bounds hf (D := cube d L) measurableSet_Icc (Box.cubeFinite d L) t).1
  have h₂ := pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)/L)) 1) d
  refine (div_le_div_of_nonneg_right (hle.trans (mul_le_mul_of_nonneg_right h₂ h₁))
    (by positivity)).trans_eq ?_
  unfold boxPressure
  rw [show (N:ℝ)/L+1 = (1+L/(N:ℝ))*(N/(L:ℝ)) by field_simp,mul_pow,div_pow]
  field_simp

lemma limit (hf : Repulsive f) (hU : Unions f) (t : ℝ) :
    Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t)) := by
  let S := {x | ∃ N : ℕ, 0 < N ∧ x = boxPressure f N t}
  have hs : S.Nonempty := ⟨_,1,by decide,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨N,_,rfl⟩
    exact (on_cubes hf N t).1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact ha.trans_le (csInf_le hb ⟨N,hn,rfl⟩)
  intro b hb
  obtain ⟨_,⟨L,hL,rfl⟩,hle⟩ := exists_lt_of_csInf_lt hs hb
  have hc : Tendsto (fun N : ℕ => (1 + (L:ℝ)/N)^d * boxPressure f L t)
      atTop (𝓝 (boxPressure f L t)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_natCast_atTop_atTop.const_div_atTop (L:ℝ)) |>.pow d).mul_const
      (boxPressure f L t)
  filter_upwards [eventually_gt_atTop 0,hc.eventually (gt_mem_nhds hle)] with N hn hh
  exact (comparison hf hU t N L hn hL).trans_lt hh

lemma convex (hf : Repulsive f) (hU : Unions f) :
    ConvexOn ℝ Set.univ (physicalPressure f) := by
  refine ⟨convex_univ,?_⟩
  intro t ht s hs a b ha hb hab
  exact le_of_tendsto_of_tendsto' (limit hf hU _)
    (((limit hf hU t).const_smul a).add ((limit hf hU s).const_smul b))
    fun N => (box_convex hf N).2 ht hs ha hb hab

end
end MayerRatios.Physical
