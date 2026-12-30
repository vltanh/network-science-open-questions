module

public import SparseColours.ProfileScale
public import SparseColours.ProfileConvergence

/-! Applying the all-orders bound in the interior of the random graph process. -/

@[expose] public section
open Filter Topology Set
noncomputable section

namespace SparseColours.Profiles

open Occ
open Real (sqrt)

variable {q : ℕ} [NeZero q] {R Γ n r k i : ℕ} {C V : ℝ}

private lemma scale_bound (hn : 1 ≤ n)
    (h : |(fwdDiff 1)^[k] (failureProb (Fin n) q r) i| ≤ (C * sqrt ((k:ℝ)/n))^k) :
    |grid (failureProb (Fin n) q r) (sqrt n) k i| ≤ (C * sqrt k)^k := by
  have hp : 0 < sqrt n := by positivity
  rw [grid, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.sqrt_div (by positivity)]
  congr 1
  field_simp

private def Controlled (q : ℕ) [NeZero q] (Γ n r : ℕ) (C : ℝ) : Prop :=
  ∀ k i : ℕ, Interior Γ n k i →
    |grid (failureProb (Fin n) q r) (sqrt n) k i| ≤ (C * sqrt k)^k

private lemma controlled (hq : 3 ≤ q) (H : SharpDifferences) (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ r : ℕ, Controlled q Γ n r C := by
  obtain ⟨C,hC,h⟩ := H.failure 4 Γ
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hh hn
  intro r k i hi
  cases k with
  | zero =>
    obtain ⟨hl,hu⟩ := failure_bounds (Fin n) q r i
    simpa [grid, abs_of_nonneg hl] using hu
  | succ k =>
    exact scale_bound hn (hh q hq r i (k+1) hi.1 (by omega) hi.2.1 hi.2.2)

private lemma profile_increment (x y : ℝ) (hn : 1 ≤ n) (h : Controlled q Γ n r C)
    (hx : Interior Γ n (k+1) (profileIndex q n r x))
    (hy : Interior Γ n (k+1) (profileIndex q n r y)) :
    |meshProfile q n r k y - meshProfile q n r k x| ≤
      (C * sqrt (k+1 : ℕ))^(k+1) * |coordinate q n r y - coordinate q n r x| := by
  rw [coordinate_sub]
  exact grid_increment (P:=failureProb (Fin n) q r) (k:=k) (by positivity)
    (fun i hi => h _ _ (hx.interval hy hi))

private lemma profile_remainder (x y : ℝ) (hn : 1 ≤ n) (hC : 0 < C)
    (h : Controlled q Γ n r C) (hx : Interior Γ n (k+2) (profileIndex q n r x))
    (hy : Interior Γ n (k+2) (profileIndex q n r y)) :
    |meshProfile q n r k y - meshProfile q n r k x -
      (coordinate q n r y - coordinate q n r x) * meshProfile q n r (k+1) x| ≤
      (C * sqrt (k+2 : ℕ))^(k+2) * (coordinate q n r y - coordinate q n r x)^2 := by
  rw [coordinate_sub]
  exact grid_remainder (P:=failureProb (Fin n) q r) (k:=k) (by positivity)
    (by positivity) (fun i hi => h _ _ (hx.interval hy hi))

private lemma mesh_estimates {ρ r : ℕ → ℕ} (hC : 0 < C) (hρ : Tendsto ρ atTop atTop)
    (he : ∀ᶠ j in atTop, Enclosure (Fin (ρ j)) q (r j) Γ V (meanAt q (ρ j) (r j)))
    (hc : ∀ᶠ j in atTop, Controlled q Γ (ρ j) (r j) C) :
    Estimates (fun j => meshProfile q (ρ j) (r j))
      (fun j => coordinate q (ρ j) (r j)) (fun k => (C * sqrt k)^k) := by
  have hpos := hρ.eventually (eventually_ge_atTop 1)
  have hi (k : ℕ) (x : ℝ) : ∀ᶠ j in atTop,
      Interior Γ (ρ j) k (profileIndex q (ρ j) (r j) x) :=
    (rounded_eventually k hρ he (tendsto_const_nhds (x:=x))).mono fun _ hj => hj.1
  constructor
  · intro x
    exact coordinate_limit (hρ.comp tendsto_fst) (tendsto_fst.eventually he) tendsto_snd
  · intro k x
    filter_upwards [hc, hi k x] with j hc' hj
    exact hc' _ _ hj
  · intro k x
    have hf : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 x) atTop := tendsto_fst
    have hy := rounded_eventually (k+1) (hρ.comp hf) (hf.eventually he) tendsto_snd
    filter_upwards [hf.eventually hc, hf.eventually hpos, hf.eventually (hi (k+1) x), hy]
      with p hc' hp hx hy'
    exact profile_increment x p.2 hp hc' hx hy'.1
  · intro k x y
    filter_upwards [hc, hpos, hi (k+2) x, hi (k+2) y] with j hc' hp hx hy
    exact profile_remainder x y hp hC hc' hx hy

lemma estimates (hq : 3 ≤ q) (R : ℕ) (H : SharpDifferences) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ r : ℕ → ℕ}, Tendsto ρ atTop atTop →
      (∀ᶠ j in atTop, r j ≤ R*ρ j) →
      Estimates (fun j => meshProfile q (ρ j) (r j))
        (fun j => coordinate q (ρ j) (r j)) (fun k => (C * sqrt k)^k) := by
  obtain ⟨Γ,V,_,he⟩ := enclosures hq R
  obtain ⟨C,hC,hc⟩ := controlled hq H Γ
  refine ⟨C,hC,?_⟩
  intro ρ r hρ hr
  refine mesh_estimates (Γ:=Γ) (V:=V) hC hρ ?_ ?_
  · filter_upwards [hρ.eventually he, hr] with j hj hr'
    exact hj (r j) hr'
  · filter_upwards [hρ.eventually hc] with j hj
    exact hj (r j)

end SparseColours.Profiles
