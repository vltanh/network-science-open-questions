module

public import ReceiverTest.ScoreDesign

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q : ℝ}

/-- The score for receiver effects lies in the orthogonal complement of the sender design
inside the full design. -/
def efficientSpace (x : Fin n → ℝ) (b : ℝ) :=
  (senderSpace x b)ᗮ ⊓ fullSpace x b

lemma full_finrank (hr : regular x b c C q) (hn : 4 ≤ n) :
    Module.finrank ℝ (fullSpace x b) + 1 = n+n := by
  let u : Effects n := (fun _ => 1, fun _ => -1)
  let i : Fin n := ⟨0,by omega⟩
  have hu : u ≠ 0 := by
    intro h
    exact one_ne_zero (α := ℝ) (congrArg (fun z : Effects n => z.1 i) h)
  have hk : (design x b).ker = Submodule.span ℝ {u} := by
    apply le_antisymm
    · intro w hw
      rw [Submodule.mem_span_singleton]
      refine ⟨w.1 i,?_⟩
      ext k
      · change w.1 i * 1 = w.1 k
        linarith only [design_entry_zero hr hn w hw i i, design_entry_zero hr hn w hw k i]
      · change w.1 i * (-1) = w.2 k
        linarith only [design_entry_zero hr hn w hw i k]
    · apply Submodule.span_le.mpr
      rintro _ ⟨rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext z
      change Real.sqrt (weight x b z.1 z.2) * value x b u z.1 z.2 = 0
      simp [value, u]
  have h := (design x b).finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton hu, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin] at h
  exact h

lemma sender_finrank (hr : regular x b c C q) (hn : 4 ≤ n) :
    Module.finrank ℝ (senderSpace x b) = n := by
  let S := (design x b).comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ))
  have hs : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    ext i
    simpa using design_entry_zero hr hn (u,0) hu i i
  change Module.finrank ℝ S.range = _
  rw [LinearMap.finrank_range_of_inj hs, Module.finrank_pi, Fintype.card_fin]

lemma efficient_finrank (hr : regular x b c C q) (hn : 4 ≤ n) :
    Module.finrank ℝ (efficientSpace x b) = n-1 := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal (sender_le_full x b)
  rw [sender_finrank hr hn] at h
  unfold efficientSpace
  have h' := full_finrank hr hn
  omega

lemma nested_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {U V : Submodule ℝ H} (h : U ≤ V) (z : H) :
    ‖V.starProjection z‖^2 - ‖U.starProjection z‖^2 =
      ‖(Uᗮ ⊓ V : Submodule ℝ H).starProjection z‖^2 := by
  have hu := U.starProjection_apply_mem z
  have hm : V.starProjection z - U.starProjection z ∈ (Uᗮ ⊓ V : Submodule ℝ H) := by
    refine ⟨?_, V.sub_mem (V.starProjection_apply_mem z) (h hu)⟩
    intro w hw
    rw [real_inner_comm, inner_sub_left, projection_inner _ _ _ (h hw),
      projection_inner _ _ _ hw, sub_self]
  have hp := Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := z) hm (by
    intro w hw
    rw [inner_sub_left, inner_sub_left, projection_inner _ _ _ hw.2, hw.1 _ hu]
    ring)
  have he := hm.1 _ hu
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero, real_inner_comm] at he
  rw [hp, norm_sub_sq_real, he]
  ring

lemma quadraticScore_eq (hr : regular x b c C q) (A : Digraph n) :
    quadraticScore x b A = ‖(efficientSpace x b).orthogonalProjectionOnto (eta x b A)‖^2 := by
  rw [quadraticScore, full_sSup hr, sender_sSup hr]
  exact nested_projection (sender_le_full x b) (eta x b A)

abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {ι : Type} [Fintype ι] {k : ℕ} {p : ι → State → ℝ} {V : ι → State → Vec k}
    {d L : ℝ}

def varAt (p : State → ℝ) (V : State → Vec k) (w : Vec k) :=
  ∑ s, p s * ⟪V s,w⟫^2

def energyAt (p : State → ℝ) (V : State → Vec k) :=
  ∑ s, p s * ‖V s‖^2

/-- Independent draws from the categorical blocks have total covariance the identity.
The leverage bound controls the largest possible block norm. -/
structure Frame (p : ι → State → ℝ) (V : ι → State → Vec k) (d L : ℝ) : Prop where
  degree : 1 ≤ d
  constant : 0 < L
  nonneg : ∀ i s, 0 ≤ p i s
  mass : ∀ i, ∑ s, p i s = 1
  mean : ∀ i w, ∑ s, p i s * ⟪V i s,w⟫ = 0
  cov : ∀ w, ∑ i, varAt (p i) (V i) w = ‖w‖^2
  leverage : ∀ i s, d * ‖V i s‖^2 ≤ L

lemma projected_frame (hr : regular x b c C q) (hn : 4 ≤ n) (hd : 1 ≤ n*q) :
    ∃ V : Pair n → State → Vec (n-1), Frame (weight x b) V (n*q) (16*K c C) ∧
      ∀ A, quadraticScore x b A = ‖∑ e, V e (draw A e)‖^2 := by
  let W := efficientSpace x b
  let R : W ≃ₗᵢ[ℝ] Vec (n-1) :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr (efficient_finrank hr hn))).repr
  let V := fun e s => R (W.orthogonalProjectionOnto (atom x b e s))
  have hrep (w : Vec (n-1)) :
      ∃ u : Effects n, ‖design x b u‖ = ‖w‖ ∧
        ∀ e s, ⟪V e s,w⟫ = value x b u e s := by
    have hw : (R.symm w : E n) ∈ fullSpace x b := (R.symm w).property.2
    obtain ⟨u,hu⟩ := hw
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      exact R.symm.norm_map _
    · intro e s
      unfold V
      rw [LinearIsometryEquiv.inner_map_eq_flip,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← hu, atom_inner_design hr]
  refine ⟨V, ⟨hd, mul_pos (by norm_num) hr.K_pos, fun i s => (hr.weight_pos i s).le,
    hr.weight_sum, ?_, ?_, ?_⟩, ?_⟩
  · intro e w
    obtain ⟨u,_,hu⟩ := hrep w
    simp only [hu]
    exact (value_moments hr u e).1
  · intro w
    obtain ⟨u,hnorm,hu⟩ := hrep w
    simp only [varAt, hu]
    rw [← norm_design_sum hr, hnorm]
  · intro e s
    obtain ⟨u,hnorm,hu⟩ := hrep (V e s)
    have h := value_le hr hn u e s
    rw [← hu, hnorm, real_inner_self_eq_norm_sq] at h
    rcases eq_or_ne (V e s) 0 with he|he
    · rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact (mul_pos (by norm_num) hr.K_pos).le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr he))
    simpa only [sq (‖V e s‖^2), mul_assoc] using h
  · intro A
    rw [quadraticScore_eq hr]
    simp only [V, ← map_sum, LinearIsometryEquiv.norm_map]
    rfl

lemma varAt_nonneg (h : Frame p V d L) (i : ι) (w : Vec k) : 0 ≤ varAt (p i) (V i) w :=
  sum_nonneg fun s _ => mul_nonneg (h.nonneg i s) (sq_nonneg _)

lemma varAt_le (h : Frame p V d L) (i : ι) (w : Vec k) : varAt (p i) (V i) w ≤ ‖w‖^2 :=
  (single_le_sum (f := fun j => varAt (p j) (V j) w)
    (fun j _ => varAt_nonneg h j w) (mem_univ i)).trans_eq (h.cov w)

lemma energyAt_nonneg (h : Frame p V d L) (i : ι) : 0 ≤ energyAt (p i) (V i) :=
  sum_nonneg fun s _ => mul_nonneg (h.nonneg i s) (sq_nonneg _)

lemma energyAt_le (h : Frame p V d L) (i : ι) : d * energyAt (p i) (V i) ≤ L := by
  rw [energyAt, mul_sum]
  calc
    _ ≤ ∑ s, p i s * L := by
      refine sum_le_sum fun s _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.leverage i s) (h.nonneg i s)
    _ = _ := by rw [← sum_mul, h.mass, one_mul]

lemma energyAt_eq_sum (p : State → ℝ) (V : State → Vec k) :
    energyAt p V = ∑ j, varAt p V (EuclideanSpace.single j 1) := by
  simp only [energyAt, varAt, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_sum]
  rw [sum_comm]

lemma energy_sum (h : Frame p V d L) : ∑ i, energyAt (p i) (V i) = k := by
  simp only [energyAt_eq_sum]
  rw [sum_comm]
  simp [h.cov]

end Score
end ReceiverTest
