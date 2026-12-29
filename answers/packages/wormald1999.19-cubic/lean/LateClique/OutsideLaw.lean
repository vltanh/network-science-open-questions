module

public import LateClique.OutsideLimit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

/-- Labelled shape probabilities and both the point and tail probabilities of the mass outside the largest component.
See `main:outside`. -/
theorem outsideLaw (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    (∀ n : ℕ, 4*k ≤ n → ∑ F ∈ shapes d k, outsideShape n d F = outsideMass n d k) ∧
    ∃ A : EdgeSet k → ℝ,
      (∀ F ∈ shapes d k, ∃ L : ℝ, 0 < L ∧
        Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j)
          Filter.atTop (nhds L) ∧
        A F = (2*((d-1).factorial:ℝ))^k * L / k.factorial ∧
        Filter.Tendsto (fun n => outsideShape n d F * (Real.log n)^(k*(d-1)))
          (evenOrders d) (nhds (A F))) ∧
      Filter.Tendsto (fun n => outsideMass n d k * (Real.log n)^(k*(d-1)))
        (evenOrders d) (nhds (∑ F ∈ shapes d k, A F)) ∧
      Filter.Tendsto (fun n => outsideTail n d k * (Real.log n)^(k*(d-1)))
        (evenOrders d) (nhds (∑ F ∈ shapes d k, A F)) := by
  have hh (F : EdgeSet k) : ∃ L : ℝ, F ∈ shapes d k →
      0 < L ∧ Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j) atTop (𝓝 L) ∧
      Tendsto (fun n => finalMean (V:=Fin n) d (outsideLabel d F) * (log n)^(k*(d-1)))
        (evenOrders d) (𝓝 ((2*((d-1).factorial:ℝ))^k * L / k.factorial)) := by
    by_cases h : F ∈ shapes d k
    · obtain ⟨L,hL⟩ := label_residue_limit hd hk (mem_filter.mp h).2
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun hf => (h hf).elim⟩
  choose L hL using hh
  let A (F : EdgeSet k) := (2*((d-1).factorial:ℝ))^k * L F / k.factorial
  have ht := outside_all hk A (fun F hf => (hL F hf).2.2)
  refine ⟨fun n hn => outside_normalization hk hn d,A,?_,
    regular_normalize hd _ _ ht,regular_normalize hd _ _ (tail_residue_limit hd k ht)⟩
  intro F hf
  obtain ⟨hp,h₁,h₂⟩ := hL F hf
  refine ⟨L F,hp,h₁,rfl,?_⟩
  simpa only [outsideShape,finalMean,Fintype.card_fin] using
    regular_normalize hd _ _ h₂

end LateClique
