module

public import Broom.Defs

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def energy (f : V → ℝ) := ∑ i, (f i)^2

private def pairing (f g : V → ℝ) := ∑ i, f i * ∑ j ∈ G.neighborFinset i, g j

private lemma pairingSymm (f g : V → ℝ) : pairing G f g = pairing G g f := by
  simp only [pairing, neighborFinset_eq_filter, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases a : G.Adj i j
  · simp [a,a.symm,mul_comm]
  have b : ¬G.Adj j i := fun h => a h.symm
  simp [a,b]

private lemma energyScale (f : V → ℝ) (a : ℝ) :
    energy (fun i => f i/a) = energy f / a^2 := by
  simp only [energy, div_eq_mul_inv, mul_pow, inv_pow, ← sum_mul]

private lemma pairingScale (f : V → ℝ) (a : ℝ) :
    pairing G (fun i => f i/a) (fun i => f i/a) = pairing G f f / a^2 := by
  simp only [pairing, div_eq_mul_inv, ← sum_mul]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← inv_pow]
  ring

private lemma energyBound (f : V → ℝ) (i : V) : (f i)^2 ≤ energy f :=
  single_le_sum (f := fun j => (f j)^2) (fun j _ => sq_nonneg (f j)) (mem_univ i)

variable [DecidableEq V]

private lemma rayleighMax (o : V) :
    ∃ f : V → ℝ, (∀ i, 0 ≤ f i) ∧ energy f = 1 ∧
      ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → 0 < energy z → pairing G z z ≤ pairing G f f * energy z := by
  let S := Set.Icc (fun _ : V => (0:ℝ)) (fun _ => 1) ∩ {f | energy f = 1}
  have ec : Continuous (energy (V := V)) :=
    continuous_finsetSum univ fun i _ => (continuous_apply i).pow 2
  have pc : Continuous (fun f => pairing G f f) :=
    continuous_finsetSum univ fun i _ => (continuous_apply i).mul
      (continuous_finsetSum (G.neighborFinset i) fun j _ => continuous_apply j)
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_eq ec continuous_const)
  have non : S.Nonempty := by
    refine ⟨fun i => if o=i then 1 else 0, ⟨?_,?_⟩, ?_⟩
    · intro i
      dsimp
      split <;> norm_num
    · intro i
      dsimp
      split <;> norm_num
    · change energy _ = 1
      simp [energy, ite_pow]
  obtain ⟨f, hf, best⟩ := compact.exists_isMaxOn non pc.continuousOn
  refine ⟨f, hf.1.1, hf.2, ?_⟩
  intro z hz p
  let a := Real.sqrt (energy z)
  have pa : 0 < a := Real.sqrt_pos.mpr p
  have sq : a^2 = energy z := Real.sq_sqrt p.le
  have s : (fun i => z i/a) ∈ S := by
    refine ⟨⟨fun i => div_nonneg (hz i) pa.le, fun i => (div_le_one pa).mpr ?_⟩, ?_⟩
    · exact (Real.le_sqrt (hz i) p.le).mpr (energyBound z i)
    · change energy _ = 1
      rw [energyScale, sq, div_self p.ne']
  have h : pairing G (fun i => z i/a) (fun i => z i/a) ≤ pairing G f f := best s
  rwa [pairingScale, sq, div_le_iff₀ p] at h

private def shift (f : V → ℝ) (i : V) (t : ℝ) :=
  fun j => f j + if i=j then t else 0

private lemma energyShift (f : V → ℝ) (i : V) (t : ℝ) :
    energy (shift f i t) = energy f + (2*t*f i+t^2) := by
  have h (j : V) :
      (shift f i t j)^2 = (f j)^2 + if i=j then 2*t*f j+t^2 else 0 := by
    unfold shift
    split <;> ring
  simp only [energy, h, sum_add_distrib, Fintype.sum_ite_eq]

private lemma shiftLeft (f g : V → ℝ) (i : V) (t : ℝ) :
    pairing G (shift f i t) g = pairing G f g + t * ∑ j ∈ G.neighborFinset i, g j := by
  simp only [pairing, shift, add_mul, ite_mul, zero_mul, sum_add_distrib, Fintype.sum_ite_eq]

private lemma pairingShift (f : V → ℝ) (i : V) (t : ℝ) :
    pairing G (shift f i t) (shift f i t) =
      pairing G f f + 2*t * ∑ j ∈ G.neighborFinset i, f j := by
  rw [shiftLeft, pairingSymm G f, shiftLeft]
  have s : ∑ j ∈ G.neighborFinset i, shift f i t j = ∑ j ∈ G.neighborFinset i, f j := by
    simp [shift, sum_add_distrib]
  rw [s]
  ring
end


section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma linearPart (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 2*t*a ≤ b*t^2) : a ≤ 0 := by
  by_contra! ha
  let t := a/(b+1)
  have ht : 0 < t := by unfold t; positivity
  have eq : t*(b+1) = a := div_mul_cancel₀ _ (by positivity)
  have d : b*t < 2*a := by linarith
  linarith [h t ht, mul_lt_mul_of_pos_left d ht]

private lemma nonnegativeEquations [DecidableEq V] (f : V → ℝ)
    (pos : ∀ i, 0 ≤ f i) (unit : energy f = 1)
    (best : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → 0 < energy z →
      pairing G z z ≤ pairing G f f * energy z) :
    ∀ i, (∑ j ∈ G.neighborFinset i, f j) = pairing G f f * f i := by
  let x := pairing G f f
  have p : 0 ≤ x := sum_nonneg (fun i _ =>
    mul_nonneg (pos i) (sum_nonneg (fun j _ => pos j)))
  have ub (i : V) : (∑ j ∈ G.neighborFinset i, f j) ≤ x * f i := by
    rw [← sub_nonpos]
    apply linearPart _ x p
    intro t ht
    have u : ∀ j, 0 ≤ shift f i t j := by
      intro j
      exact add_nonneg (pos j) (by split <;> positivity)
    have q : 0 < energy (shift f i t) := by
      rw [energyShift, unit]
      have := pos i
      positivity
    have h := best (shift f i t) u q
    rw [pairingShift, energyShift, unit] at h
    dsimp [x]
    linarith
  have s : ∀ i ∈ univ, f i * (∑ j ∈ G.neighborFinset i, f j) ≤ x * (f i)^2 := by
    intro i _
    linarith [mul_le_mul_of_nonneg_left (ub i) (pos i)]
  have e : ∑ i, f i * (∑ j ∈ G.neighborFinset i, f j) = ∑ i, x * (f i)^2 := by
    rw [← mul_sum]
    change x = x * energy f
    rw [unit,mul_one]
  intro i
  rcases (pos i).eq_or_lt with h|h
  · have b := ub i
    have a := sum_nonneg (s := G.neighborFinset i) (fun j _ => pos j)
    change _ = x*f i
    rw [← h, mul_zero] at b ⊢
    exact le_antisymm b a
  · have b := (sum_eq_sum_iff_of_le s).mp e i (mem_univ i)
    apply mul_left_cancel₀ h.ne'
    change _ = f i * (x * f i)
    linarith

omit [Fintype V] [DecidableRel G.Adj] in
lemma connectedPropagation (C : G.Connected) (P : V → Prop) {o : V} (base : P o)
    (step : ∀ v, P v → ∀ u, G.Adj v u → P u) : ∀ v, P v := by
  have walk {v u : V} (p : G.Walk v u) (h : P u) : P v := by
    induction p with
    | nil => exact h
    | cons a _ ih => exact step _ (ih h) _ a.symm
  intro v
  obtain ⟨p⟩ := C v o
  exact walk p base

lemma totalNormalization {w : V → ℝ} {x : ℝ} (hw : ∀ i, 0 < w i)
    (e : ∀ i, (∑ j ∈ G.neighborFinset i, w j) = x*w i) (p : 0 < ∑ j, w j) :
    UnitMass G x (fun i => w i / ∑ j, w j) := by
  refine ⟨fun i => div_pos (hw i) p, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ p.ne']
  · intro i
    simp only [div_eq_mul_inv, ← sum_mul, e, mul_assoc]
end

/-- The maximum of the adjacency quadratic form on the nonnegative unit sphere
gives a positive eigenvector of a finite connected graph. See `lem:perron`. -/
theorem perronExists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) :
    ∃ (x : ℝ) (w : V → ℝ), UnitMass G x w := by
  obtain ⟨o⟩ := C.nonempty
  obtain ⟨f,h,u,b⟩ := rayleighMax G o
  have e := nonnegativeEquations f h u b
  have pos : ∀ v, 0 < f v := by
    intro i
    by_contra! bad
    have z : ∀ v, f v = 0 := by
      apply connectedPropagation C (fun v => f v = 0) (le_antisymm bad (h i))
      intro v hv j adj
      have a := e v
      rw [hv, mul_zero] at a
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => h k)).mp a j
        ((G.mem_neighborFinset v j).mpr adj)
    have a : energy f = 0 := by simp [energy,z]
    linarith
  exact ⟨pairing G f f, _, totalNormalization pos e
    (sum_pos (fun i _ => pos i) ⟨o,mem_univ o⟩)⟩


private lemma ratioComparison {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : ℝ} {w z : V → ℝ} (hn : ∃ i, 0 < w i)
    (hz : ∀ v, 0 < z v) (ew : ∀ v, x*w v ≤ ∑ u ∈ G.neighborFinset v, w u)
    (ez : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y*z v) :
    x ≤ y ∧ (G.Connected → x = y → ∃ c : ℝ, 0 < c ∧ ∀ v, w v = c * z v) := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨o,_,max⟩ := univ.exists_max_image (fun j => w j/z j) ⟨i,mem_univ i⟩
  let c := w o/z o
  have p : 0 < c := (div_pos hi (hz i)).trans_le (max i (mem_univ i))
  have b (v : V) : w v ≤ c*z v := (div_le_iff₀ (hz v)).mp (max v (mem_univ v))
  have e : w o = c*z o := (div_mul_cancel₀ _ (hz o).ne').symm
  have a : 0 < w o := e.symm ▸ mul_pos p (hz o)
  have upper (v : V) : (∑ u ∈ G.neighborFinset v, w u) ≤ c*(y*z v) := by
    rw [← ez, mul_sum]
    exact sum_le_sum (fun u _ => b u)
  constructor
  · apply (mul_le_mul_iff_left₀ a).mp
    calc
      _ ≤ c*(y*z o) := (ew o).trans (upper o)
      _ = y*w o := by rw [e]; ring
  · intro C eq
    refine ⟨c,p,connectedPropagation C (fun v => w v = c * z v) e ?_⟩
    intro v hv u adj
    have lower := ew v
    rw [eq, hv] at lower
    have h : (∑ i ∈ G.neighborFinset v, w i) = ∑ i ∈ G.neighborFinset v, c*z i := by
      rw [← mul_sum, ez]
      linarith [upper v]
    exact (sum_eq_sum_iff_of_le (fun i _ => b i)).mp h u ((G.mem_neighborFinset v u).mpr adj)

/-- The Perron eigenvalue dominates the norm of every adjacency eigenvalue,
including the complex ones. See `lem:perron`. -/
theorem perronDominates {V K : Type} [Fintype V] [NormedField K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) (w : V → ℝ) (E : UnitMass G x w)
    (y : K) (z : V → K) (ne : ∃ v, z v ≠ 0)
    (eqn : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y * z v) :
    ‖y‖ ≤ x := by
  obtain ⟨i,hi⟩ := ne
  have h (v : V) : ‖y‖ * ‖z v‖ ≤ ∑ u ∈ G.neighborFinset v, ‖z u‖ := by
    rw [← norm_mul, ← eqn]
    exact norm_sum_le _ _
  exact (ratioComparison G (w := fun v => ‖z v‖) ⟨i,norm_pos_iff.mpr hi⟩
    E.pos h E.equation).1

/-- On a connected graph all positive eigenvectors are positive multiples of
each other with the same eigenvalue. See `lem:perron`. -/
theorem perronUnique {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Connected) (x y : ℝ) (w z : V → ℝ) (hw : ∀ v, 0 < w v) (hz : ∀ v, 0 < z v)
    (ew : ∀ v, (∑ u ∈ G.neighborFinset v, w u) = x * w v)
    (ez : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y * z v) :
    x = y ∧ ∃ c : ℝ, 0 < c ∧ ∀ v, w v = c * z v := by
  obtain ⟨o⟩ := C.nonempty
  have a := ratioComparison G ⟨o, hw o⟩ hz (fun v => (ew v).symm.le) ez
  have b := ratioComparison G ⟨o, hz o⟩ hw (fun v => (ez v).symm.le) ew
  have t := le_antisymm a.1 b.1
  exact ⟨t,a.2 C t⟩

end Broom
