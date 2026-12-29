module

public import LateClique.ComponentLimit
public import LateClique.TailLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

/-- Probability of a prescribed regular graph on a fixed isolated set with regular exterior.
See `main:components`. -/
theorem prescribedLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k)
    (he : Target d E) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun m : ℕ => costScale d (m+k)^k *
        process (V := Fin k ⊕ Fin m) d (realizes d E))
        (evenOrders d) (nhds ((2*((d-1).factorial:ℝ))^k * L)) := by
  obtain ⟨L,hL,ht,_⟩ := tailLaw hk hd E he
  refine ⟨L,hL,ht,?_⟩
  have hlim : Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * tailProb E E j)
      atTop (𝓝 (2^k*L)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_assoc] using ht.const_mul (2^k)
  have hh := component_estimate hd hk (fun m => realizes (m:=m) d E)
    (fun m => realize_sides d m E)
    (a := tailProb E E) (fun i m => endpoint_target (by omega) E he m i)
    (fun i => (tail_pos he (Subset.refl _) i).le) hlim
  rw [← mul_assoc,← mul_pow,mul_comm _ (2:ℝ)] at hh
  exact hh

/-- Probability of a prescribed deficient clique with regular exterior. See `prop:tiny`. -/
theorem tinyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (hkd : k ≤ d) :
    Filter.Tendsto (fun m : ℕ => costScale d (m+k)^k *
      process d (smallFinish d (leftSide k m))) (evenOrders d)
      (nhds (((d-1).factorial:ℝ)^k * ∏ i ∈ range k, ((2*i+1:ℕ):ℝ))) := by
  apply component_estimate hd hk (fun m => smallFinish d (leftSide k m))
    (fun m => tiny_sides d k m) (a := smallProb k)
    (fun i m => endpoint_tiny hk hkd m i) _ (smallLimit k)
  intro j
  exact prod_nonneg fun _ _ => by positivity

end LateClique
