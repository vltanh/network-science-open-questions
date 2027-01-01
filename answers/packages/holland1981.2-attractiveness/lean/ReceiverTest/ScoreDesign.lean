module

public import ReceiverTest.ScoreCoercivity

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {n : ℕ}

def fullSpace (x : Fin n → ℝ) (b : ℝ) := (design x b).range

def senderSpace (x : Fin n → ℝ) (b : ℝ) :=
  ((design x b).comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ))).range

/-- The full design for `fit = true`, and the sender design for `fit = false`. -/
def space (x : Fin n → ℝ) (b : ℝ) (fit : Bool) :=
  if fit then fullSpace x b else senderSpace x b

/-- Coordinate evaluation in the full design, including diagonal positions. -/
def coord (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) : E n :=
  Classical.epsilon (fun z : E n =>
    z ∈ fullSpace x b ∧ ∀ w : Effects n, ⟪z,design x b w⟫ = w.1 i + w.2 j)

def project (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (y : Fin n → Fin n → ℝ) :=
  (space x b fit).starProjection (∑ i, ∑ j, y i j • coord x b i j)

def quadraticFit (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (A : Digraph n) :=
  (space x b fit).starProjection (eta x b A)

variable {x : Fin n → ℝ} {b c C q : ℝ}

lemma sender_le_full (x : Fin n → ℝ) (b : ℝ) : senderSpace x b ≤ fullSpace x b :=
  LinearMap.range_comp_le_range _ _

lemma mem_space_iff (fit : Bool) (z : E n) :
    z ∈ space x b fit ↔
      ∃ w : Effects n, (fit = false → w.2 = 0) ∧ design x b w = z := by
  cases fit
  · change (∃ u : Fin n → ℝ, design x b (u,0) = z) ↔ _
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(u,0), fun _ => rfl, hu⟩
    · rintro ⟨⟨u,v⟩,hv,hu⟩
      have hv' : v = 0 := hv rfl
      exact ⟨u, hv' ▸ hu⟩
  · change (∃ w : Effects n, design x b w = z) ↔ _
    simp

lemma design_entry_zero (hr : regular x b c C q) (hn : 4 ≤ n)
    (w : Effects n) (hw : design x b w = 0) (i j : Fin n) : w.1 i + w.2 j = 0 := by
  have h := entry_le hr hn w i j
  rw [hw, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h (mul_pos hn' hr.2.2.1))
    (sq_nonneg _))

private lemma coord_spec (hr : regular x b c C q) (hn : 4 ≤ n) (i j : Fin n) :
    coord x b i j ∈ fullSpace x b ∧ ∀ w, ⟪coord x b i j,design x b w⟫ = w.1 i + w.2 j := by
  unfold coord
  apply Classical.epsilon_spec (p := fun z : E n =>
    z ∈ fullSpace x b ∧ ∀ w : Effects n, ⟪z,design x b w⟫ = w.1 i + w.2 j)
  let R := design x b
  obtain ⟨r,hr'⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  let a : Effects n →ₗ[ℝ] ℝ := {
    toFun := fun w => w.1 i + w.2 j
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp [mul_add] }
  let L : R.range →L[ℝ] ℝ := (a.comp r).toContinuousLinearMap
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ R.range).surjective L
  refine ⟨v, v.property, ?_⟩
  intro w
  have he : R (r (R.rangeRestrict w)) = R w :=
    congrArg Subtype.val (LinearMap.congr_fun hr' (R.rangeRestrict w))
  have hz := design_entry_zero hr hn (r (R.rangeRestrict w) - w)
    (by rw [map_sub, show design x b (r (R.rangeRestrict w)) = design x b w from he, sub_self]) i j
  change ⟪v,R.rangeRestrict w⟫ = w.1 i + w.2 j
  rw [← InnerProductSpace.toDual_apply_apply,hv]
  change (r (R.rangeRestrict w)).1 i + (r (R.rangeRestrict w)).2 j = w.1 i + w.2 j
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at hz
  linarith

lemma coord_mem (hr : regular x b c C q) (hn : 4 ≤ n) (i j : Fin n) :
    coord x b i j ∈ fullSpace x b := by
  exact (coord_spec hr hn i j).1

lemma coord_inner_design (hr : regular x b c C q) (hn : 4 ≤ n)
    (w : Effects n) (i j : Fin n) :
    ⟪coord x b i j, design x b w⟫ = w.1 i + w.2 j := by
  exact (coord_spec hr hn i j).2 w

lemma coord_le (hr : regular x b c C q) (hn : 4 ≤ n) (i j : Fin n) :
    n*q*‖coord x b i j‖^2 ≤ 4*K c C := by
  obtain ⟨w,hw⟩ : ∃ w, design x b w = coord x b i j := coord_mem hr hn i j
  have h := entry_le hr hn w i j
  rw [← coord_inner_design hr hn w i j, hw, real_inner_self_eq_norm_sq] at h
  rcases eq_or_ne (coord x b i j) 0 with hz|hz
  · rw [hz, norm_zero]
    have hK := hr.K_pos
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  simpa only [sq (‖coord x b i j‖^2), mul_assoc] using h

lemma projection_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] (u v : H) (hv : v ∈ S) :
    ⟪S.starProjection u,v⟫ = ⟪u,v⟫ := by
  rw [S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hv]

lemma project_mem (fit : Bool) (y : Fin n → Fin n → ℝ) :
    project x b fit y ∈ space x b fit := by
  exact (space x b fit).starProjection_apply_mem _

lemma project_inner_design (hr : regular x b c C q) (hn : 4 ≤ n)
    (fit : Bool) (y : Fin n → Fin n → ℝ) (w : Effects n) (hw : fit = false → w.2 = 0) :
    ⟪project x b fit y,design x b w⟫ =
      ∑ i, ∑ j, y i j * (w.1 i + w.2 j) := by
  have h := (mem_space_iff (x := x) (b := b) fit (design x b w)).mpr ⟨w,hw,rfl⟩
  rw [project, projection_inner _ _ _ h]
  simp only [sum_inner, real_inner_smul_left, coord_inner_design hr hn]

lemma quadraticFit_eq (hr : regular x b c C q) (hn : 4 ≤ n)
    (fit : Bool) (A : Digraph n) :
    quadraticFit x b fit A = project x b fit (centeredArc x b A) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (project_mem fit _)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := (mem_space_iff fit z).mp hz
  rw [inner_sub_left, eta_inner_design hr, project_inner_design hr hn fit _ _ hw]
  unfold off
  simp only [sub_eq_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [centeredArc, hij]

lemma quadraticFit_mem (fit : Bool) (A : Digraph n) :
    quadraticFit x b fit A ∈ space x b fit := by
  exact (space x b fit).starProjection_apply_mem _

lemma quadraticLog_gap (hr : regular x b c C q) (fit : Bool) (A : Digraph n)
    (w : Effects n) (hw : fit = false → w.2 = 0) :
    quadraticLog x b A w.1 w.2 =
      ‖quadraticFit x b fit A‖^2 - ‖design x b w - quadraticFit x b fit A‖^2 := by
  have h := (mem_space_iff (x := x) (b := b) fit (design x b w)).mpr ⟨w,hw,rfl⟩
  rw [quadraticLog_eq hr, norm_sub_sq_real, real_inner_comm (quadraticFit x b fit A),
    quadraticFit, projection_inner _ _ _ h]
  ring

lemma full_sSup (hr : regular x b c C q) (A : Digraph n) :
    sSup (Set.range (fun w : Effects n => quadraticLog x b A w.1 w.2)) =
      ‖quadraticFit x b true A‖^2 := by
  obtain ⟨w,hw,he⟩ := (mem_space_iff true _).mp (quadraticFit_mem (x := x) (b := b) true A)
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨w,?_⟩
    have h := quadraticLog_gap hr true A w hw
    rw [he, sub_self, norm_zero] at h
    simpa using h
  · rintro _ ⟨u,rfl⟩
    exact (quadraticLog_gap hr true A u (by simp)).trans_le (sub_le_self _ (sq_nonneg _))

lemma sender_sSup (hr : regular x b c C q) (A : Digraph n) :
    sSup (Set.range (fun u => quadraticLog x b A u 0)) =
      ‖quadraticFit x b false A‖^2 := by
  obtain ⟨⟨u,v⟩,hv,he⟩ := (mem_space_iff false _).mp (quadraticFit_mem (x := x) (b := b) false A)
  have hv' : v = 0 := hv rfl
  subst v
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨u,?_⟩
    have h := quadraticLog_gap hr false A (u,0) hv
    rw [he, sub_self, norm_zero] at h
    simpa using h
  · rintro _ ⟨a,rfl⟩
    exact (quadraticLog_gap hr false A (a,0) (by simp)).trans_le (sub_le_self _ (sq_nonneg _))

end Score
end ReceiverTest
