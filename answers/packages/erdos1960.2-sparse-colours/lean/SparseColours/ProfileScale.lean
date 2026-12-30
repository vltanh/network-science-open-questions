module

public import SparseColours.ProfileGrid
public import SparseColours.Centre

/-! The centred coordinate of a rounded argument and the interior mesh range. -/

@[expose] public section
open Filter Topology Set
noncomputable section

namespace SparseColours.Profiles

open Occ
open Real (sqrt)

variable {q : ℕ} [NeZero q] {n r Γ k i a b : ℕ} {C V : ℝ}

def coordinate (q : ℕ) [NeZero q] (n r : ℕ) (x : ℝ) : ℝ :=
  ((profileIndex q n r x:ℝ) - meanAt q n r) / sqrt n

lemma coordinate_sub (x y : ℝ) :
    coordinate q n r y - coordinate q n r x =
      ((profileIndex q n r y:ℝ) - profileIndex q n r x) / sqrt n := by
  unfold coordinate
  ring

lemma coordinate_sq (x : ℝ) :
    (coordinate q n r x)^2 = ((profileIndex q n r x:ℝ) - meanAt q n r)^2 / n := by
  rw [coordinate, div_pow, Real.sq_sqrt (by positivity)]

lemma probability (q : ℕ) [NeZero q] (n r : ℕ) (x : ℝ) :
    meshProfile q n r 0 x ∈ Icc (0:ℝ) 1 := by
  simpa [meshProfile, Set.mem_Icc] using failure_bounds (Fin n) q r (profileIndex q n r x)

/-- Indices at which the estimate for differences of order k applies. -/
def Interior (Γ n k i : ℕ) : Prop :=
  1 ≤ i ∧ n ≤ 4*i ∧ i+k ≤ Γ*n

lemma Interior.interval (ha : Interior Γ n k a) (hb : Interior Γ n k b)
    (hi : i ∈ uIcc a b) : Interior Γ n k i := by
  rw [mem_uIcc] at hi
  unfold Interior at *
  omega

private lemma rounded {x L : ℝ} (hn : 1 ≤ n)
    (he : Enclosure (Fin n) q r Γ V (meanAt q n r))
    (hx : |x| ≤ L) (hs : (L+k+1) * sqrt n ≤ 1/8 * n) :
    Interior Γ n k (profileIndex q n r x) ∧ |x - coordinate q n r x| ≤ 1 / sqrt n := by
  have hl := he.lower
  have hu := he.upper
  rw [Fintype.card_fin] at hl hu
  have hp : 0 < sqrt n := by positivity
  have ho := sqrtn_one hn
  have hk := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α:=ℝ) k)
  have hx₁ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hp.le
  have hx₂ := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hp.le
  have h₁ : (profileIndex q n r x:ℝ) ≤ meanAt q n r + sqrt n * x :=
    Nat.floor_le (by linarith only [hl,hx₁,hs,hk,ho,Nat.cast_nonneg (α:=ℝ) k])
  have h₂ : meanAt q n r + sqrt n * x < (profileIndex q n r x:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · have hlow : n ≤ 4*profileIndex q n r x := by
      exact_mod_cast (show (n:ℝ) ≤ 4*profileIndex q n r x by
        linarith only [hl,hx₁,h₂,hs,hk,ho,Nat.cast_nonneg (α:=ℝ) k])
    refine ⟨by omega, hlow, ?_⟩
    exact_mod_cast (show (profileIndex q n r x:ℝ) + k ≤ (Γ:ℝ)*n by
      linarith only [hu,hx₂,h₁,hs,hk,ho,Nat.cast_nonneg (α:=ℝ) n])
  · rw [coordinate, abs_le]
    constructor <;> field_simp <;> linarith only [h₁,h₂]

section Moving

variable {ι : Type*} {l : Filter ι} {ρ r : ι → ℕ} {x : ι → ℝ} {x₀ : ℝ}

lemma rounded_eventually (k : ℕ) (hρ : Tendsto ρ l atTop)
    (he : ∀ᶠ j in l, Enclosure (Fin (ρ j)) q (r j) Γ V (meanAt q (ρ j) (r j)))
    (hx : Tendsto x l (𝓝 x₀)) :
    ∀ᶠ j in l, Interior Γ (ρ j) k (profileIndex q (ρ j) (r j) (x j)) ∧
      |x j - coordinate q (ρ j) (r j) (x j)| ≤ 1 / sqrt (ρ j) := by
  have ha := hx.abs.eventually_lt_const (show |x₀| < |x₀| + 1 by linarith)
  have hs := root_scale (|x₀| + 1 + k + 1) (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [he, ha, hρ.eventually hs, hρ.eventually (eventually_ge_atTop 1)]
    with j hj hx' hs' hn
  exact rounded hn hj hx'.le hs'

lemma coordinate_limit (hρ : Tendsto ρ l atTop)
    (he : ∀ᶠ j in l, Enclosure (Fin (ρ j)) q (r j) Γ V (meanAt q (ρ j) (r j)))
    (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun j => coordinate q (ρ j) (r j) (x j)) l (𝓝 x₀) := by
  refine hx.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ ((charge_zero 1).comp hρ))
  filter_upwards [rounded_eventually 0 hρ he hx] with j hj
  rw [Real.dist_eq]
  exact hj.2

lemma within_window {δ : ℝ} (hδ : 0 < δ) (hρ : Tendsto ρ l atTop)
    (hz : Tendsto (fun j => coordinate q (ρ j) (r j) (x j)) l (𝓝 x₀)) :
    ∀ᶠ j in l, |(profileIndex q (ρ j) (r j) (x j):ℝ) - meanAt q (ρ j) (r j)| ≤ δ * ρ j := by
  have ha := hz.abs.eventually_lt_const (show |x₀| < |x₀| + 1 by linarith)
  filter_upwards [ha, hρ.eventually (root_scale (|x₀|+1) hδ),
    hρ.eventually (eventually_ge_atTop 1)] with j hj hs hn
  have hp : 0 < sqrt (ρ j) := by positivity
  rw [coordinate, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at hj
  exact hj.le.trans hs

end Moving

end SparseColours.Profiles
