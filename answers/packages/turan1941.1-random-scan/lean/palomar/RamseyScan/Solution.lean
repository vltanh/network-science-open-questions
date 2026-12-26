module

public import RamseyScan.Growth

public section

open Finset Filter Real RamseyScan

namespace RamseyScanChallenge

/-- The visit rule uses the state just before the tested time. -/
theorem scan_rule {α : Type} (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ) :
    Run H x τ P (scan H x τ P) := by
  exact RamseyScan.scan_rule H x τ P

/-- Every forbidden set at a cutoff was initially forbidden and unchanged. -/
theorem no_birth {α : Type} (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ)
    (hτ : Function.Injective τ) (c : Bool) (F : Finset α)
    (hF : F ∈ H c) (hm : Mono (scan H x τ P) c F) :
    Mono x c F ∧ ∀ t ≤ P, Mono (scan H x τ t) c F := by
  exact RamseyScan.no_birth H x τ P hτ c F hF hm

/-- Any surviving set yields a fragment on fewer than twice the threshold
many nodes. Its tests need the early part of the trajectory only. -/
theorem witness {α : Type} [Fintype α] (H : Family α) (x : α → Bool)
    (τ : α → ℕ) (T P h : ℕ) (c : Bool)
    (hτ : Function.Injective τ) (ht : T ≤ P) (hh : 2 ≤ h)
    (hp : Permanent H τ P)
    (bad : ∃ F ∈ H c, Mono (scan H x τ P) c F) :
    ∃ w : Fragment α, Tests H x τ T P h c (scan H x τ T) w := by
  exact RamseyScan.witness H x τ T P h c hτ ht hh hp bad

/-- At most this many distinct pairs can be first after deleting up to L points. -/
theorem first_pairs {α : Type} [DecidableEq α] (K : Finset α) (L : ℕ)
    (labels : Finset (Finset α)) (rank : Finset α → ℕ) (hr : Set.InjOn rank labels)
    (h : ∀ e ∈ labels, #e = 2 ∧ ∃ S ⊆ K, #(K \ S) ≤ L ∧ e ⊆ S ∧
      ∀ f ∈ labels, f ⊆ S → rank e ≤ rank f) :
    #labels + 1 ≤ 2^(L+1) := by
  exact RamseyScan.first_pairs K L labels rank hr h

/-- Total old-vertex incidences are independent of the exposure order. -/
theorem old_identity {α : Type} [DecidableEq α] (A : Finset α) (F : List (Finset α)) :
    oldVertices A F + #(A ∪ F.toFinset.biUnion id) = #A + (F.map Finset.card).sum := by
  exact RamseyScan.old_identity A F

/-- Joint avoidance under local independence and small neighbourhood sums. -/
theorem avoidance {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (w : α → ℝ) (E : ι → Finset α) (N : ι → Finset ι)
    (hw : ∀ x, 0 ≤ w x) (ht : mass w univ = 1) (hl : LocalLaw w E N)
    (hs : ∀ i, mass w (E i) ≤ 1/8)
    (hn : ∀ i, ∑ j ∈ N i, mass w (E j) ≤ 1/8) (S : Finset ι) :
    mass w (clear E S) ≤ exp (∑ i ∈ S,
      ((2 * ∑ j ∈ N i, mass w (E i ∩ E j)) - mass w (E i))) := by
  exact RamseyScan.avoidance w E N hw ht hl hs hn S

/-- Chance of no blocker in the ideal tree. Outer thinning selects unsuccessful
candidates. Inner thinning requires all early pairs to have the correct colour. -/
theorem ideal_unblocked (y T : ℝ) :
    pgf (y * exp T) (1 - pgf (2*T) (1/2)) = exp (-y) := by
  exact RamseyScan.ideal_unblocked y T

/-- An explicit finite enumeration criterion for a colouring avoiding both targets. -/
theorem finite_bound (n k a h L₀ L r : ℕ) (p e l : ℝ)
    (hh : 2 ≤ h) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (hl : 0 < l) (hs : e+l < 1)
    (ha : average n k a h L₀ L r p e l < 1) :
    Avoids n k a := by
  exact RamseyScan.finite_bound n k a h L₀ L r p e l hh hp hp' he hl hs ha

/-- A finite-depth invariant for the integral recurrence. -/
theorem moment_bound (D σ ξ T Q u v : ℝ) (k j : ℕ)
    (hd : 0 < D) (hs : 0 < σ) (hx : 0 < ξ) (ht : 0 < T)
    (hq : 0 < Q) (hu : 0 < u) (hv : 0 < v)
    (hv₁ : v ≤ σ/2) (hv₂ : Q*v ≤ ξ/2)
    (hu' : (4*D/σ)*exp (-σ*T/2) + 2*D*Q*k*exp (-ξ*k/2) ≤ u)
    (hv' : 2*D*(exp u-1+exp (-ξ*k)) ≤ v) :
    (series D σ ξ T Q k j).1 ≤ u ∧ (series D σ ξ T Q k j).2 ≤ v := by
  exact RamseyScan.moment_bound D σ ξ T Q u v k j hd hs hx ht hq hu hv hv₁ hv₂ hu' hv'

/-- The choice of the early cutoff makes the root terms exponentially small. -/
theorem root_decay (D σ ξ Q : ℝ) (H : ℕ)
    (hd : 0 < D) (hs : 0 < σ) (hx : 0 < ξ) (hq : 0 < Q)
    (hq' : 2 < σ*Q/2) (hh : 2+3*Q < H * Real.log 2) :
    ∃ T > (0:ℝ), Tendsto (fun k : ℕ =>
      exp (2*k) * rootTerms D σ ξ T Q k (H*k)) atTop (nhds 0) := by
  exact RamseyScan.root_decay D σ ξ Q H hd hs hx hq hq' hh

/-- Conditional on the finite witness count estimate, the desired colourings
exist at the rounded target orders. -/
theorem lower_bound (a : ℕ) (C D σ : ℝ)
    (hd : 0 < D) (hs : 0 < σ) (hen : Enumeration a C D σ) :
    ∀ᶠ k : ℕ in atTop, Avoids (size a k C) k a := by
  exact RamseyScan.lower_bound a C D σ hd hs hen

/-- The normalized lower bound for any sequence of forcing orders.
The estimate on finite configurations is explicit in the hypothesis. -/
theorem diverges (a : ℕ) (R : ℕ → ℕ) (hR : ∀ k, ¬ Avoids (R k) k a)
    (hen : ∀ C : ℝ, ∃ D > (0:ℝ), ∃ σ > (0:ℝ), Enumeration a C D σ) :
    Tendsto (fun k : ℕ => exp 1 * R k / (Real.sqrt 2 * (2:ℝ)^(((k:ℝ)+a/2)/2)) -
      k - Real.log k/2) atTop atTop := by
  exact RamseyScan.diverges a R hR hen

/-- A polynomial bound for the first pairs when L can grow. -/
theorem first_pairs_quad {α : Type} [DecidableEq α] (K : Finset α) (L : ℕ)
    (labels : Finset (Finset α)) (rank : Finset α → ℕ) (hr : Set.InjOn rank labels)
    (h : ∀ e ∈ labels, #e = 2 ∧ ∃ S ⊆ K, #(K \ S) ≤ L ∧ e ⊆ S ∧
      ∀ f ∈ labels, f ⊆ S → rank e ≤ rank f) :
    #labels ≤ L*(L+1)+1 := by
  exact RamseyScan.first_pairs_quad K L labels rank hr h

/-- Growth rates of the intensity, the additive term and the early cutoff. -/
theorem growth_limits :
    Tendsto loadRate atTop atTop ∧
    Tendsto (fun k => Real.log (loadRate k) - log₄ k) atTop (nhds 0) ∧
    Tendsto (fun k => gCut k / log₂ k) atTop (nhds 0) := by
  exact RamseyScan.growth_limits

/-- The tree sum tends to zero for the explicit varying parameters. -/
theorem growth_decay : Tendsto gTerms atTop (nhds 0) := by
  exact RamseyScan.growth_decay

/-- The conditional avoidance result for a growing intensity. -/
theorem growing_bound (a : ℕ) (hen : GrowthEnumeration a) :
    ∀ᶠ k : ℕ in atTop, Avoids (gSize a k) k a := by
  exact RamseyScan.growing_bound a hen

/-- At every fixed gap in the clique orders the extra term is at least
the fourth iterated logarithm plus a constant, up to any fixed loss. -/
theorem growing_offset (a : ℕ) (R : ℕ → ℕ) (hR : ∀ k, ¬ Avoids (R k) k a)
    (hen : GrowthEnumeration a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, log₄ k + offset a - ε <
      exp 1 * R k / (Real.sqrt 2 * (2:ℝ)^(((k:ℝ)+a/2)/2)) - k - Real.log k/2 := by
  exact RamseyScan.growing_offset a R hR hen ε he

end RamseyScanChallenge
