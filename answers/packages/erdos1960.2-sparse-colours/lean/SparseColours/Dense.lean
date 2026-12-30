module

public import SparseColours.DenseCounts
public import SparseColours.DenseScales

/-! A small vertex set with enough internal edges to exceed the defect budget. -/

@[expose] public section
open Filter Topology
noncomputable section

namespace SparseColours

open Occ
open Real (exp)

namespace Dense

variable {n m k D Γ u q : ℕ} {δ β y : ℝ}

private lemma factor (hn : 0 < n) (hΓ : 0 < Γ) (hδ : 0 < δ)
    (hu : u ≤ D*k) (hm : δ*(4*Γ*D)*n ≤ m) :
    δ * ((u:ℝ)/n) ≤ (m:ℝ)/(2*↑(Γ*k)) * ((k:ℝ)^2/2) / (n:ℝ)^2 := by
  have hu' : (u:ℝ) ≤ (D:ℝ)*k := by exact_mod_cast hu
  rw [Nat.cast_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ δ*Γ*n by positivity),
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg k)]

private lemma cost_bound (hk : k ≤ u) (hu : 0 < u) (hun : u ≤ n)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : ((Γ*k:ℕ):ℝ) ≤ β*u) (hy : δ * ((u:ℝ)/n) ≤ y) :
    (1/2 * exp (-12) * δ^Γ * ((u:ℝ)/n)^β)^u ≤
      1/2 * exp (-(12*(k:ℝ))) * y^(Γ*k) := by
  have hn := hu.trans_le hun
  have hx : 0 < (u:ℝ)/n := by positivity
  have hx' : (u:ℝ)/n ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hun
  have he : (1/2 * exp (-12))^u ≤ 1/2 * exp (-(12*(k:ℝ))) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    apply mul_le_mul (pow_le_of_le_one (by norm_num) (by norm_num) hu.ne') _
      (by positivity) (by norm_num)
    rw [Real.exp_le_exp]
    linarith only [(Nat.cast_le.mpr hk : (k:ℝ) ≤ u)]
  have hp : (((u:ℝ)/n)^β)^u ≤ ((u:ℝ)/n)^(Γ*k) := by
    rw [← Real.rpow_mul_natCast hx.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hx hx' hL).trans_eq (Real.rpow_natCast _ _)
  have hd : (δ^Γ)^u ≤ δ^(Γ*k) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hδ.le hδ' (Nat.mul_le_mul_left _ hk)
  rw [mul_pow, mul_pow, mul_assoc]
  refine mul_le_mul he ?_ (by positivity) (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hy _)
  rw [mul_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

private lemma small_set [NeZero q] (hD : 0 < D) (hΓ : 0 < Γ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/12) (hk : 4*Γ+4 ≤ k) (hku : k ≤ u) (hu : u ≤ D*k)
    (hL : ((Γ*k:ℕ):ℝ) ≤ β*u) (hf : 1/2 ≤ failureProb (Fin k) q (D*k) (Γ*k))
    (hs : (u:ℝ) ≤ δ*n) (ha : δ*(4*Γ*D)*n ≤ m) (hm : m ≤ n) (hv : m ≤ n.choose 2) :
    (1/2 * exp (-12) * δ^Γ * ((u:ℝ)/n)^β)^u ≤ failureProb (Fin n) q (u-1) m := by
  have hsize : 12*u ≤ n := by
    exact_mod_cast (show 12*(u:ℝ) ≤ n by
      linarith only [hs,mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg n)])
  have hk' : (k:ℝ) ≤ u := by exact_mod_cast hku
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have ht : 2*(Γ*k) ≤ m := by
    exact_mod_cast (show 2*((Γ:ℝ)*k) ≤ m by
      linarith only [ha, mul_le_mul_of_nonneg_left (hk'.trans hs) (Nat.cast_nonneg Γ),
        mul_le_mul_of_nonneg_left hd (show 0 ≤ δ*Γ*n by positivity),
        show 0 ≤ δ*Γ*n by positivity])
  have hkpos : 0 < k := by omega
  have hy := factor (by omega : 0 < n) hΓ hδ hu ha
  exact (cost_bound hku (by omega) (by omega) hδ (by linarith) hL hy).trans
    (confined (by omega : u-1 ≤ D*k) hk (by omega) (by positivity) le_rfl ht hm hv hf)

end Dense

/-- For every positive linear lower bound on the time, a concentrated block
forces failure with logarithmic cost at most (q+ε)u log(n/u) + O(u). -/
theorem dense_deviation (q : ℕ) [NeZero q] (hq : 3 ≤ q) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (c δ : ℝ) (U : ℕ), 0 < c ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u m : ℕ, U ≤ u → (u:ℝ) ≤ δ*n → a*n ≤ m → m ≤ n.choose 2 →
        (c * ((u:ℝ)/n)^((q:ℝ)+ε))^u ≤ failureProb (Fin n) q (u-1) m := by
  obtain ⟨D,Γ,hD,hΓ,he⟩ := Dense.internal hq hε
  obtain ⟨U,hU⟩ := eventually_atTop.mp he
  let δ := min (1/12) (min a 1 / (4*(Γ:ℝ)*D))
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : δ*(4*Γ*D) ≤ min a 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨1/2 * exp (-12) * δ^Γ, δ, U, by positivity, hδ, Eventually.of_forall ?_⟩
  intro n u m hu hs hm hv
  obtain ⟨k,hk,hku,hu',hL,hf⟩ := hU u hu
  have ht : δ*(4*Γ*D)*n ≤ ↑(min m n) := by
    rw [Nat.cast_min]
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (hb.trans (min_le_left _ _)) (by positivity)).trans hm
    · exact mul_le_of_le_one_left (by positivity) (hb.trans (min_le_right _ _))
  exact (Dense.small_set hD hΓ hδ (min_le_left _ _) hk hku hu' hL hf hs ht
    (min_le_right _ _) ((min_le_left _ _).trans hv)).trans
    (failure_mono q _ _ (min_le_left _ _))

end SparseColours
