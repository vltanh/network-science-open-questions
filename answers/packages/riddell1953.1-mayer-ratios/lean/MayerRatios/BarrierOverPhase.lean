module

public import MayerRatios.BarrierOverAngle

@[expose] public section

namespace MayerRatios.Barrier.Over

open Filter Topology Finset MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

/-- The two oscillating terms in the denominator on the imaginary axis. -/
def phase (h y : ℝ) : ℂ × ℂ :=
  (exp (-axis y), exp (-(1+(h:ℂ))*axis y))

lemma phase_norm (h y : ℝ) : ‖(phase h y).1‖ = 1 ∧ ‖(phase h y).2‖ = 1 := by
  simp [phase, norm_exp, mul_re, axis_re]

lemma phase_compact (h : ℝ) : IsCompact (closure (Set.range (phase h))) := by
  refine (isCompact_closedBall (0 : ℂ × ℂ) 1).closure_of_subset ?_
  rintro _ ⟨y,rfl⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, (phase_norm h y).1, (phase_norm h y).2]
  simp

lemma phase_nonzero {h : ℝ} {q : ℂ × ℂ} (hq : q ∈ closure (Set.range (phase h))) :
    q.1 ≠ 0 ∧ q.2 ≠ 0 := by
  have he : Set.EqOn (fun z : ℂ × ℂ => (‖z.1‖, ‖z.2‖)) (fun _ => ((1:ℝ), (1:ℝ)))
      (Set.range (phase h)) := by
    rintro _ ⟨y,rfl⟩
    exact Prod.ext (phase_norm h y).1 (phase_norm h y).2
  have ht := he.closure (by fun_prop) continuous_const hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ht
  exact ⟨norm_pos_iff.mp (h₁.symm ▸ one_pos), norm_pos_iff.mp (h₂.symm ▸ one_pos)⟩

def relative (q u : ℂ × ℂ) : ℂ × ℂ := (q.1 / u.1, q.2 / u.2)

lemma phase_sub (h a b : ℝ) :
    phase h (a-b) = relative (phase h a) (phase h b) := by
  have hs : axis (a-b) = axis a - axis b := by simp [axis, mul_sub]
  have hn : -axis (a-b) = -axis a - -axis b := by rw [hs]; ring
  unfold phase relative
  rw [hn,hs,mul_sub,exp_sub,exp_sub]

lemma adjust {h c y : ℝ} {q : ℂ × ℂ} (hq : q ∈ closure (Set.range (phase h)))
    {U : Set (ℝ × ℝ × ℂ × ℂ)} (hU : U ∈ 𝓝 (0,c,1,1)) :
    ∀ᶠ x : ℝ × ℂ × ℂ in 𝓝 (0,q), ∃ b : ℝ,
      (x.1, c+x.1*(y-b), relative x.2 (phase h b)) ∈ U := by
  obtain ⟨h₁,h₂⟩ := phase_nonzero hq
  have hu : ContinuousAt (fun u => ((0:ℝ),c,relative q u)) q := by
    unfold relative
    fun_prop (disch := assumption)
  have hv : ∀ᶠ u in 𝓝 q, ((0:ℝ),c,relative q u) ∈ interior U :=
    hu.eventually_mem (by simpa only [relative,div_self h₁,div_self h₂] using
      (interior_mem_nhds.mpr hU))
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually hv).exists
  have hc : Continuous (fun x : ℝ × ℂ × ℂ =>
      (x.1,c+x.1*(y-b),relative x.2 (phase h b))) := by
    unfold relative
    fun_prop
  have ht := (hc.tendsto (0,q)).eventually_mem (s := U) (by
    simpa using mem_interior_iff_mem_nhds.mp hb)
  exact ht.mono fun _ hx => ⟨b,hx⟩

/-- A uniform phase adjustment from compactness of the closure of the translation orbit. -/
lemma recurrence (h c y : ℝ) {U : Set (ℝ × ℝ × ℂ × ℂ)} (hU : U ∈ 𝓝 (0,c,1,1)) :
    ∀ᶠ X : ℝ in atTop, ∃ b : ℝ, (X⁻¹,c+X⁻¹*(y-b),phase h (c*X-b)) ∈ U := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ q ∈ closure (Set.range (phase h)), ∃ b : ℝ,
      (t,c+t*(y-b),relative q (phase h b)) ∈ U :=
    (phase_compact h).eventually_forall_of_forall_eventually (fun _ hq => adjust hq hU)
  filter_upwards [tendsto_inv_atTop_zero.eventually he] with X hX
  obtain ⟨b,hb⟩ := hX (phase h (c*X)) (subset_closure ⟨_,rfl⟩)
  exact ⟨b,by rw [phase_sub]; exact hb⟩

def combined (h y : ℝ) (u : ℂ × ℂ) := (phase h y).1*u.1 + (phase h y).2*u.2

def coordinates (h y : ℝ) (x : ℝ × ℝ × ℂ × ℂ) :=
  ((x.1:ℂ),(1+axis x.2.1) / combined h y x.2.2)

lemma combined_one (h y : ℝ) : combined h y (1,1) = D h (axis y) := by
  simp [combined,phase,D]

lemma combined_phase (h y Y : ℝ) : combined h y (phase h Y) = D h (axis (y+Y)) := by
  have h₁ : -axis (y+Y) = -axis y + -axis Y := by simp [axis,mul_add,add_comm]
  have h₂ : axis (y+Y) = axis y + axis Y := by simp [axis,mul_add]
  unfold D
  rw [h₁,h₂,mul_add,exp_add,exp_add]
  rfl

lemma coordinates_center (h y c : ℝ) :
    coordinates h y (0,c,1,1) = (0,rotate (g h 0 (axis y)) c) := by
  simp [coordinates,combined_one,rotate,g,axis,div_eq_mul_inv]

lemma coordinates_at {X : ℝ} (hX : X ≠ 0) (h y c b : ℝ) :
    coordinates h y (X⁻¹,c+X⁻¹*(y-b),phase h (c*X-b)) =
      ((X:ℂ)⁻¹,g h (X:ℂ)⁻¹ (axis (y+(c*X-b)))) := by
  have he : axis (c+X⁻¹*(y-b)) = (X:ℂ)⁻¹ * axis (y+(c*X-b)) := by
    have hx := Complex.ofReal_ne_zero.mpr hX
    unfold axis
    push_cast
    field_simp
    ring
  simp only [coordinates, combined_phase, he, ofReal_inv, g]

lemma coordinates_limit {h y : ℝ} (hd : D h (axis y) ≠ 0) (c : ℝ) :
    Tendsto (coordinates h y) (𝓝 (0,c,1,1)) (𝓝 (0,rotate (g h 0 (axis y)) c)) := by
  rw [← coordinates_center]
  have hn : combined h y (1,1) ≠ 0 := by rwa [combined_one]
  unfold coordinates
  refine ContinuousAt.tendsto (ContinuousAt.prodMk (by fun_prop) ?_)
  apply ContinuousAt.div
  · unfold axis
    fun_prop
  · unfold combined
    fun_prop
  · exact hn

/-- An imaginary pressure with the same scaled activity as a pressure further left. -/
lemma scaled {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {W : ℂ × ℂ → ℂ}
    (hL : ∀ᶠ w in 𝓝 0, W (0,g h 0 w) = w)
    (hA : ∀ z ∈ ball (1/2 : ℂ) r, AnalyticAt ℂ W (0,z)) :
    ∀ᶠ X : ℝ in atTop, ∃ w : ℂ, w.re = 0 ∧ D h w ≠ 0 ∧
      g h (X:ℂ)⁻¹ w ∈ ball (1/2 : ℂ) r ∧ (W ((X:ℂ)⁻¹,g h (X:ℂ)⁻¹ w)).re < 0 := by
  obtain ⟨y,c,_,hd,hξ,hneg⟩ := direction hh hr hL hA
  have ht := coordinates_limit hd c
  have ht' := (hA _ hξ).continuousAt.tendsto.comp ht
  have h₂ := (continuous_snd.tendsto _).comp ht
  have h₃ := (continuous_re.tendsto _).comp ht'
  have hd' : ∀ᶠ x : ℝ × ℝ × ℂ × ℂ in 𝓝 (0,c,1,1), combined h y x.2.2 ≠ 0 := by
    have hc : Continuous (fun x : ℝ × ℝ × ℂ × ℂ => combined h y x.2.2) := by
      unfold combined
      fun_prop
    exact (hc.tendsto (0,c,1,1)).eventually_ne (by dsimp; rwa [combined_one])
  let U : Set (ℝ × ℝ × ℂ × ℂ) := {x | combined h y x.2.2 ≠ 0 ∧
    (coordinates h y x).2 ∈ ball (1/2 : ℂ) r ∧ (W (coordinates h y x)).re < 0}
  have hu : U ∈ 𝓝 (0,c,1,1) :=
    hd'.and ((h₂.eventually (isOpen_ball.mem_nhds hξ)).and (h₃.eventually (gt_mem_nhds hneg)))
  filter_upwards [recurrence h c y hu,eventually_gt_atTop 0] with X hX hx
  obtain ⟨b,hb⟩ := hX
  simp only [U, Set.mem_ofPred_eq, combined_phase, coordinates_at hx.ne'] at hb
  exact ⟨axis (y+(c*X-b)),axis_re _,hb⟩

end
end MayerRatios.Barrier.Over
