module

public import DimerLimit.Zone

@[expose] public section

open Finset

namespace DimerLimit

open Filter Topology

noncomputable def topSize {V : Type*} (G : Edges V) := (ensemble G).sup card

def Separating {Γ : Type*} [AddGroup Γ] {H : ℕ → Type*} [∀ n, AddGroup (H n)]
    (φ : ∀ n, Γ →+ H n) : Prop :=
  ∀ S : Finset Γ, ∀ᶠ n in atTop, Set.InjOn (φ n) ↑S

theorem top_saturated {V : Type*} (G : Edges V) : Saturated G (topSize G) := by
  obtain ⟨M,h,e⟩ := exists_max_image (ensemble G) card (exists_match G)
  have s : #M = topSize G := le_antisymm (le_sup h) (Finset.sup_le_iff.mpr e)
  exact ⟨⟨M,mem_filter.mpr ⟨h,s⟩⟩,fun _ f => le_sup f⟩

variable {A Γ : Type*} [DecidableEq A] [Fintype A] [Nonempty A] [AddGroup Γ]
    {D : Finset (A × A × Γ)} {b : A × A × Γ → ℝ}
    {H : ℕ → Type*} [∀ n, AddGroup (H n)] [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    {φ : ∀ n, Γ →+ H n} {G : ∀ n, Edges (A × H n)} {y : ∀ n, Finset (A × H n) → ℝ}

theorem cyclic_cauchy (s : ∀ n, Periodic D b (φ n) (G n) (y n))
    (t : Separating φ) : LocalCauchy G y := by
  intro r δ hd
  obtain ⟨N,u⟩ := eventually_atTop.mp (t (offsets D r))
  exact ⟨N,fun m hm n hn => (s m).coupled (s n) (u m hm) (u n hn) hd⟩

omit [∀ n, DecidableEq (H n)] in
theorem quotient_growth (A : Type*) [Fintype A] [Nonempty A] [Infinite Γ] (t : Separating φ) :
    Tendsto (fun n => sizeOfGraph (A × H n)) atTop atTop := by
  classical
  refine tendsto_atTop.mpr (fun z => ?_)
  obtain ⟨k,hk⟩ := exists_nat_gt z
  obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq Γ k
  filter_upwards [t S] with n hn
  apply hk.le.trans
  apply Nat.cast_le.mpr
  rw [Fintype.card_prod,← hs,← card_image_of_injOn hn]
  exact (card_le_univ _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)

/-- Cyclic boundary conditions for finite-range periodic weights. The limits
cover maximum-cardinality matchings and all feasible prescribed sizes. -/
theorem cyclic [Infinite Γ] (s : ∀ n, Periodic D b (φ n) (G n) (y n))
    (t : Separating φ) :
    ∃ (P : ℝ → ℝ) (ρ : ℝ),
      (∀ μ, Tendsto (fun n => perSite (G n) (y n) μ) atTop (𝓝 (P μ))) ∧
      Tendsto (fun n => topSize (G n) / sizeOfGraph (A × H n)) atTop (𝓝 ρ) ∧
      BddBelow (Set.range (fun μ => P μ - ρ*μ)) ∧
      Tendsto (fun n => entropy (G n) (y n) (topSize (G n))) atTop (𝓝 (endpoint P ρ)) ∧
      Tendsto (fun μ => P μ - ρ*μ) atTop (𝓝 (endpoint P ρ)) ∧
      ∀ (j : ℕ → ℕ) (r : ℝ), (∀ n, (sized (G n) (j n)).Nonempty) →
        Tendsto (fun n => j n / sizeOfGraph (A × H n)) atTop (𝓝 r) →
        BddBelow (Set.range (fun μ => P μ - r*μ)) ∧
        Tendsto (fun n => entropy (G n) (y n) (j n)) atTop (𝓝 (endpoint P r)) := by
  classical
  have g := fun n => (s n).1
  have d := fun n => (s n).degree
  have o := fun n => (s n).orbits
  have f := fun n => (s n).const
  have h := fun n => (s n).box
  have p : 0 ≤ ∑ e ∈ D, |b e| := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨P,ρ,u,v,w,z,l⟩ := local_limit g d o f h p (fun n => top_saturated (G n))
    (cyclic_cauchy s t)
  refine ⟨P,ρ,u,v,w,z,l,?_⟩
  intro j r hj hr
  exact all_sizes g d o f h p hj u (quotient_growth A t) hr

end DimerLimit
