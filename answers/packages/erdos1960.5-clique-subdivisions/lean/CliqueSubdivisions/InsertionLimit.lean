module

public import CliqueSubdivisions.InsertionScale

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

open Insertion

theorem insertion_limit (D : ℕ) (hD : 4 ≤ D) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (p q : ℕ → ℝ) (hp : Tendsto (fun k => N k * p k) atTop (𝓝 1))
    (hq : Tendsto (fun k => N k * q k) atTop (𝓝 1)) (hpq : ∀ᶠ k in atTop, p k ≤ q k)
    (V U W B : ∀ k, Finset (Fin (N k))) (C : ∀ k, Fin (N k) → Fin (N k) → Prop)
    (L : ℕ → ℕ) (s r : ℝ) (hsub : ∀ k, V k ⊆ U k ∧ U k ⊆ W k)
    (hsym : ∀ k x y, C k x y → C k y x)
    (hcap : ∀ k x, (univ.filter (C k x)).card ≤ L k)
    (hV : Tendsto (fun k => (V k).card / width (N k) D) atTop (𝓝 s))
    (hU : Tendsto (fun k => (U k).card / width (N k) D) atTop (𝓝 r))
    (hW : Tendsto (fun k => ((W k).card:ℝ) / N k) atTop (𝓝 0))
    (hB : Tendsto (fun k => (B k).card / width (N k) D) atTop (𝓝 0))
    (hL : Tendsto (fun k => L k / width (N k) D) atTop (𝓝 0)) :
    Tendsto (fun k => (N k:ℝ) * prob (incidentWeight (p k) (q k))
      (insertOK D (V k) (U k) (W k) (B k) (C k))) atTop (𝓝 ((r^D - s^D) / D.factorial)) := by
  let s₀ (k : ℕ) := seeds D (V k) (U k)
  let ℓ (k : ℕ) := loss (N k) D (W k).card (B k).card (L k) (p k) (q k)
  let f (k : ℕ) := ((U k).card:ℝ)^(D-1) * ((B k).card + (D:ℝ) * L k)
  have hr := rates_eventually hN p q hp hq hpq
  have hs : Tendsto (fun k => (N k:ℝ) * ((s₀ k).card * p k^D)) atTop
      (𝓝 ((r^D - s^D) / D.factorial)) := by
    refine scale_power hD hN p hp (fun k => ((s₀ k).card:ℝ)) _ ?_
    have ht := (choose_limit hD hN _ _ hU).sub (choose_limit hD hN _ _ hV)
    rw [← sub_div] at ht
    apply ht.congr
    intro k
    unfold s₀
    rw [← sub_div, seed_count D (hsub k).1]
  have he : Tendsto (fun k => (N k:ℝ) * (f k * p k^D)) atTop (𝓝 0) := by
    refine scale_power hD hN p hp f _ ?_
    have ht := (hU.pow (D-1)).mul (hB.add (hL.const_mul (D:ℝ)))
    rw [mul_zero, add_zero, mul_zero] at ht
    have hd : D-1+1 = D := by omega
    apply ht.congr
    intro k
    rw [div_pow, ← mul_div_assoc, ← add_div, div_mul_div_comm, ← pow_succ, hd]
  have hloss : Tendsto ℓ atTop (𝓝 0) :=
    loss_zero D hN p q hp hq _ _ _ hW (width_scale hD hN _ _ hB) (width_scale hD hN _ _ hL)
  have hl := (hs.mul (hloss.const_sub 1)).sub he
  rw [sub_zero, sub_zero, mul_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hs ?_ ?_
  · filter_upwards [hr] with k hk
    rw [mul_assoc _ _ (1 - ℓ k), ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (insertion_finite D hk (hsub k).1 (hsub k).2 _ (hsym k) (hcap k)) (Nat.cast_nonneg _)
  filter_upwards [hr] with k hk
  exact mul_le_mul_of_nonneg_left
    (insertion_upper D hk (hsub k).1 (hsub k).2 _ _) (Nat.cast_nonneg _)

end CliqueSubdivisions
