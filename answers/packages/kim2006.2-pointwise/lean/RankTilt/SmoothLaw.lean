module

public import RankTilt.GainSum
public import RankTilt.RawMoment
public import RankTilt.MomentTime
public import RankTilt.Weighted
public import RankTilt.Displacement

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem pins_generic {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    [Nonempty (I ≃ V)] (Z : Fintype (I ≃ V)) {m k D : ℕ} (hm : Fintype.card I = m)
    {R : ℕ → Finset I} (hr : windows m R) {J : V → Finset V} {Δ : Finset V → ℝ}
    {charge : Finset V → V → ℝ} (h : interactionModel D J Δ charge) (hs : sparse m k D)
    (U : Finset I) (a : I → V) :
    (∑ π ∈ @assigned (I ≃ V) I V Z (fun σ => σ) U a,
        @tilted _ Z (orderGain m k R Δ) 1 π) ≤ pinFactor 200 m ^ U.card := by
  have hZ : Z = @Equiv.instFintype I V _ _ _ _ := Subsingleton.elim _ _
  subst Z
  exact prescribedRanks m k D hm R hr J Δ charge h hs 1 ⟨zero_le_one,le_rfl⟩ U a

theorem pins_order {V : Type} [Fintype V] {m k D : ℕ} [Nonempty (Fin m ≃ V)]
    {J : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    (hm : 0 < m) (h : interactionModel D J Δ charge) (hs : sparse m k D) :
    pinned (orderGain m k (block m) Δ) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty V := ⟨(Classical.arbitrary (Fin m ≃ V)) ⟨0,hm⟩⟩
  exact pins_generic (inferInstance : Fintype (Fin m ≃ V)) (Fintype.card_fin _)
    (block_windows m) h hs

/-- The smooth log partition is at most the reference sum plus the finite correction. -/
theorem smoothUpper {V : Type} [Fintype V] {m ℓ D k r h : ℕ} [Nonempty (Fin m ≃ V)]
    {H J L R : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {z : ℕ → ℝ} {ρ c u E : ℝ} (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (hs : smoothRegime m ℓ D k r h c u E) :
    Real.log ((∑ π : Fin m ≃ V, Real.exp (orderGain m k (block m) Δ π)) /
        Fintype.card (Fin m ≃ V)) ≤
      (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + smoothCorrection m ℓ D k r h ρ c u E := by
  let F := orderGain m k (block m) Δ
  let P := rawPairs m H (c*((ℓ:ℝ)/m))
  let Q := rest m ℓ D r H L R c u
  let W := controlled (m:=m) ℓ D h H J
  let A := c^2*((ℓ:ℝ)^3/m)*(1-1/(m:ℝ)^2)/24 + 32*((ℓ:ℝ)^2/m)*pairBudget m ℓ
  let B := Real.log (4*((m:ℝ)+1)) + E
  let U := (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + 36*ρ*harmonicTail m 0 + 4*((r-k-h:ℕ):ℝ)
  have hm := Nat.zero_lt_of_lt hs.tail
  have hh : h ≤ m := by
    have := hs.tail
    rcases hs.early with e|⟨e,_⟩ <;> omega
  have hp := pins_order hm hd.interaction hs.pins
  have hw := controlledMass hm hh hd.pairs.1 hd.contacts.1 hp
  have hd' : mean F 0 (fun π => Real.exp (P π)) ≤ Real.exp A := by
    have h₁ := (abs_le.mp (rawPairMoment hd.pairs.1 hs.tilt hs.pair)).2
    rw [mean_zero]
    have h₂ : 0 < ∑ π, Real.exp (P π) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    have h₃ : 0 < (Fintype.card (Fin m ≃ V):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    exact (sub_le_iff_le_add'.mp h₁)
  have hq (t) (ht : t ∈ Ioc r m) :
      mean F 0 (fun π => if W π then Real.exp (Q t π) else 0) ≤ Real.exp B := by
    unfold B
    rw [Real.exp_add,Real.exp_log (by positivity)]
    exact oneMoment hm (Ioc_subset_Ioc (Nat.zero_le r) le_rfl ht)
      hd.pairs hd.contacts hd.uniform (hs.moment t ht) F
  have hw' := time_weights hs.tail hs.mix.2
  have hj := weightedTransfer F P _ Q W u _ A B U _ hs.mix.1 hw'.1 hw'.2 hs.cost hw hd' hq
    (fun _ hπ => hd.sum_upper hs hπ)
  refine hj.trans_eq ?_
  unfold A B U smoothCorrection
  ring

end RankTilt
