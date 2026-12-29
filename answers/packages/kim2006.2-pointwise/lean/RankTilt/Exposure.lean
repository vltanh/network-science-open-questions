module

public import RankTilt.Motion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t k q : ℕ}
variable {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
variable {π : Fin m ≃ V} {L α γ δ τ : ℝ} {σ : Equiv.Perm (Fin m)} {a : Fin m → V}

omit [Fintype V] in
private theorem local_excess {z : ℝ} (hz : 0 ≤ z) (hq : 0 < q) (hq' : q ≤ m)
    (H : V → Finset V) (k : ℕ) (a : Fin m → V) (i : Fin m) (v : V) :
    let u := liveTime (block m) m k q i
    let w := touches H (block m q) a v
    0 ≤ Real.exp (z*(u*w))-1 ∧
    Real.exp (z*(u*w))-1 ≤ z*Real.exp z*u*w := by
  have hu := liveTime_nonneg (block m) m k q i
  obtain ⟨hv,hv'⟩ := touches_bounds H (block m q) a v
  rw [(block_windows _).1 _ hq'] at hv'
  have hh := mul_le_mul (liveTime_bound (block m) m k hq i) hv' hv (by positivity)
  rw [one_div,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')] at hh
  let x := z*(liveTime (block m) m k q i * touches H (block m q) a v)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ z := mul_le_of_le_one_right hz hh
  have hi := increment x 0 hx
  rw [Real.exp_zero,sub_zero] at hi
  refine ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx),
    (hi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx') hx)).trans_eq ?_⟩
  unfold x
  ring

variable [Nonempty (Fin m ≃ V)]

theorem exposure_moment {F : (Fin m ≃ V) → ℝ} (hp : pinned F)
    (hd : interactionModel D H Δ charge) (hq : 0 < q) (hq' : q ≤ m) (k : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (a : Fin m → V) :
    mean F 1 (fun π => Real.exp (z*exposure H k q a π)) ≤
      Real.exp (z*Real.exp z*pinFactor 200 m*D*harmonicTail m k*q) := by
  have hm := hq.trans_le hq'
  have : Nonempty V := ⟨(Classical.arbitrary (Fin m ≃ V)) ⟨0,hm⟩⟩
  let K := pinFactor 200 m
  let u := liveTime (block m) m k q
  let w := touches H (block m q) a
  let y (i : Fin m) (v : V) := Real.exp (z*(u i*w v))-1
  have hk : 0 ≤ K := by unfold K pinFactor; positivity
  have ht : (∑ v, w v) ≤ q*(D:ℝ) := by
    simpa only [(block_windows _).1 _ hq'] using touches_total hd (block m q) a
  have hn : 0 ≤ ∑ v, w v := sum_nonneg (fun _ _ => (touches_bounds _ _ _ _).1)
  have hh := harmonic_nonneg m k
  have h₁ : (∑ i, ∑ v, y i v) ≤
      ∑ i, ∑ v, z*Real.exp z*u i*w v :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => (local_excess hz hq hq' H k a _ _).2
  simp_rw [←mul_sum] at h₁
  rw [←sum_mul,←mul_sum] at h₁
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (liveTime_sum k q (block_windows m))
    (show 0 ≤ z*Real.exp z by positivity)) ht hn (by positivity)
  have hy (i : Fin m) (v : V) : 0 ≤ y i v := (local_excess hz hq hq' H k a i v).1
  have h₃ := rankMoment (fun σ : Fin m ≃ V => σ) (tilted F 1) y K hk hy hp
  have he (π : Fin m ≃ V) : Real.exp (z*exposure H k q a π) =
      ∏ i, (1+y i (π i)) := by
    simp only [exposure,mul_sum,Real.exp_sum,y,add_sub_cancel]
    rfl
  simp_rw [he]
  refine h₃.trans (Real.exp_le_exp.mpr ?_)
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) hk).trans_eq ?_
  unfold K
  ring

/-- Exponential cost of the exposure under the smooth law. -/
def exposureCost (m D k q : ℕ) (L γ : ℝ) : ℝ :=
  let z := 8*secantCost L γ
  Real.exp (z*Real.exp z*pinFactor 200 m*D*harmonicTail m k*q)

def movingTilt (H : V → Finset V) (Δ : Finset V → ℝ)
    (k q : ℕ) (L α γ : ℝ) (a : Fin m → V) (π : Fin m ≃ V) : ℝ :=
  Real.exp (L*visits Δ α π + 4*secantCost L γ*exposure H k q a π)

omit [Fintype V] [Nonempty (Fin m ≃ V)] in
private theorem discard_combination (x y : ℝ) :
    Real.exp (x+y) ≤ (Real.exp (2*x)+Real.exp (2*y))/2 := by
  rw [two_mul,two_mul,Real.exp_add,Real.exp_add,Real.exp_add]
  nlinarith [sq_nonneg (Real.exp x-Real.exp y)]

theorem movingTilt_bound {F : (Fin m ≃ V) → ℝ} (hp : pinned F)
    (hd : interactionModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (a : Fin m → V) :
    mean F 1 (movingTilt H Δ k q L α γ a) ≤ visitCost m D L α * exposureCost m D k q L γ := by
  let z := 8*secantCost L γ
  have hz : 0 ≤ z := mul_nonneg (by norm_num) (secant_nonneg hs.large hs.gamma.1)
  let u (π : Fin m ≃ V) := Real.exp (2*L*visits Δ α π)
  let w (π : Fin m ≃ V) := Real.exp (z*exposure H k q a π)
  have h₁ : mean F 1 u ≤ visitCost m D L α :=
    visitMoment hd hp hs.alpha.1 ((show (0:ℝ) ≤ 1 by norm_num).trans hs.large)
  have h₂ : mean F 1 w ≤ exposureCost m D k q L γ :=
    exposure_moment hp hd hs.start hs.stop k hz a
  have hu := visitCost_one m D L α
  have hw : 1 ≤ exposureCost m D k q L γ := by
    have := harmonic_nonneg m k
    apply Real.one_le_exp_iff.mpr
    change 0 ≤ z*Real.exp z*pinFactor 200 m*D*harmonicTail m k*q
    unfold pinFactor
    positivity
  have he (π : Fin m ≃ V) : movingTilt H Δ k q L α γ a π ≤ (u π+w π)/2 := by
    unfold movingTilt u w z
    refine (discard_combination _ _).trans_eq ?_
    ring_nf
  refine (mean_mono F 1 he).trans ?_
  rw [mean_div,mean_add]
  nlinarith

omit [Fintype V] [Nonempty (Fin m ≃ V)] in
theorem innerProduct_pos (m q : ℕ) : 0 < innerProduct m q := by
  rw [←inside_exp]
  exact Real.exp_pos _

def outsideFactor (m q k : ℕ) (L α γ δ : ℝ) : ℝ :=
  innerProduct m q * Real.exp (L*(k+γ*q)+secantCost L γ*q*(α+δ))

omit [Fintype V] [Nonempty (Fin m ≃ V)] in
theorem outsideFactor_pos (m q k : ℕ) (L α γ δ : ℝ) : 0 < outsideFactor m q k L α γ δ :=
  mul_pos (innerProduct_pos m q) (Real.exp_pos _)

omit [Nonempty (Fin m ≃ V)] in
theorem moved_weight (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (ha : ∀ i ∈ block m q, π i = a i) (hl : localized (block m q) σ)
    (hc : ∀ i ∈ block m q, σ i ∈ cheap k q charge δ π) :
    exteriorWeight Δ q L π ≤ outsideFactor m q k L α γ δ *
      (Real.exp (orderGain m k (block m) Δ (σ.symm.trans π)) *
        movingTilt H Δ k q L α γ a (σ.symm.trans π)) := by
  unfold exteriorWeight movingTilt
  split
  next hm =>
    rw [outsideFactor,←inside_exp,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact (moved_sum hd hs ha hl hc hm).trans_eq (by ring)
  exact mul_nonneg (outsideFactor_pos _ _ _ _ _ _ _).le (by positivity)

end RankTilt
