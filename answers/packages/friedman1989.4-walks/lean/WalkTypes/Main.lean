module

public import WalkTypes.Survival
public import WalkTypes.Slices
public import WalkTypes.Interpolation
public import WalkTypes.Means

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

/-- Extract the principal polynomial from type estimates and centered trace limits. See `thm:evaluate`. -/
theorem evaluate (r b : ℕ) (q z C : ℝ) (p U : ℕ → ℕ → ℝ)
    (u : ℕ → ℕ → ℕ → ℝ) (A : ℕ → Polynomial ℝ) (P : Polynomial ℝ)
    (hb : 0 < b) (hq : 1 < q) (hz : 0 < z) (hz' : z < 1)
    (hx : 1 < q*z) (hc : 0 ≤ C)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hr : ∀ t f, avg p (t+1) f = avg p t (radial q f))
    (h0 : ∀ k m, k < m → u r k m = 0)
    (hSlices : ∀ k m : ℕ, |u r k m - (A m).eval (k : ℝ)| ≤ C * z^(2 * max k m))
    (hSum : ∀ k : ℕ, P.eval (k : ℝ) = ∑' m, (A m).eval (k : ℝ))
    (hGiant : ∀ a, 0 < a → Tendsto (centered r U a) atTop (𝓝 0))
    (hSeries : ∀ a, 0 < a → Tendsto
      (fun L => centered r U a L - expansion r b p u a L) atTop (𝓝 0)) :
    P = Polynomial.C (unitCoeff r) ∧ ∀ k : ℕ, Summable (fun m => (A m).eval (k : ℝ)) := by
  have hsum (k : ℕ) := slices k (u r k) (fun m => (A m).eval (k : ℝ)) C z hc hz hz'
    (h0 k) (hSlices k)
  refine ⟨?_, fun k => (hsum k).1⟩
  refine identify p b z (C/(1-z)) (unitCoeff r) P (layer (u r)) hp hs hz
    (div_nonneg hc (sub_nonneg.mpr hz'.le)) ?_ ?_ ?_
  · have hroot : p 0 0 = 1 := by simpa [avg] using hs 0
    obtain ⟨hn, hl, hbd⟩ := moment p q z hp hroot hr hq hz hz' hx
    have ht : Tendsto (fun L => b * L) atTop atTop :=
      tendsto_atTop_mono (fun L => Nat.le_mul_of_pos_left L hb) tendsto_id
    exact squeeze_zero
      (fun L => sum_nonneg fun k _ => mul_nonneg (hp _ _) (pow_pos hz k).le)
      (fun L => hbd (b*L))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hn hl).comp ht)
  · intro k
    rw [hSum, div_mul_eq_mul_div]
    exact (hsum k).2
  · let X := fun L j => (avg p (b*L) (layer (u (r-j))) - unitCoeff (r-j)) * ((2:ℝ)^L)^j
    have hX : ∀ a : ℕ, 0 < a → Tendsto
        (fun L => ∑ j ∈ range (r+1), X L j * (a : ℝ)^j) atTop (𝓝 0) := by
      intro a ha
      have ht := (hGiant a ha).sub (hSeries a ha)
      rw [sub_zero] at ht
      refine ht.congr fun L => ?_
      rw [sub_sub_cancel]
      unfold expansion sample X
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_assoc, mul_comm ((a : ℝ)^j)]
    simpa [X] using isolate r X hX

end WalkTypes
