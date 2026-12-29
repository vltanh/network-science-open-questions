module

public import RankTilt.Exposure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem exteriorWeight_nonneg {V : Type} {m : ℕ} (Δ : Finset V → ℝ)
    (q : ℕ) (L : ℝ) (π : Fin m ≃ V) : 0 ≤ exteriorWeight Δ q L π := by
  unfold exteriorWeight
  split <;> positivity

private theorem assignment_move {I V : Type} [Fintype I] [Fintype V]
    (Z : Fintype (I ≃ V)) (U : Finset I) (a : I → V) (T : (I ≃ V) → Finset I)
    (w g : (I ≃ V) → ℝ) (N : ℝ) (hw : ∀ π, 0 ≤ w π) (hg : ∀ π, 0 ≤ g π)
    (hc : ∀ π, N ≤ ((choices U (T π)).card:ℝ))
    (h : ∀ π : I ≃ V, (∀ i ∈ U, π i = a i) → ∀ σ : Equiv.Perm I, localized U σ →
      (∀ i ∈ U, σ i ∈ T π) → w π ≤ g (σ.symm.trans π)) :
    N*(∑ π ∈ @assigned (I ≃ V) I V Z (fun σ => σ) U a, w π) ≤ ∑ π ∈ @univ _ Z, g π := by
  have hZ : Z = @Equiv.instFintype I V _ _ _ _ := Subsingleton.elim _ _
  subst Z
  refine displacement _ _ g (fun π => choices U (T π))
    (fun π σ => σ.symm.trans π) N hw hg (fun π _ => hc π) (relocate_injective U a T) ?_
  intro π hπ σ hσ
  obtain ⟨hl,hb⟩ := choices_spec _ _ hσ
  simp only [assigned,mem_filter,mem_univ,true_and] at hπ
  exact h π hπ σ hl hb

/-- The exterior sum with prescribed labels is bounded by the partition times its displacement cost. -/
theorem exteriorAssignment {V : Type} [Fintype V] {m D k q : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {L α γ δ τ : ℝ} (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (a : Fin m → V) :
    (∑ π ∈ assigned (fun σ : Fin m ≃ V => σ) (block m q) a, exteriorWeight Δ q L π) ≤
      partition (orderGain m k (block m) Δ) 1 * moveCost m D k q L α γ δ τ := by
  let F := orderGain m k (block m) Δ
  let A := assigned (fun σ : Fin m ≃ V => σ) (block m q) a
  let C := outsideFactor m q k L α γ δ
  let Y := movingTilt H Δ k q L α γ a
  let f (π : Fin m ≃ V) := C*(Real.exp (F π)*Y π)
  let T := cheap (m:=m) k q charge δ
  let N := ((m:ℝ)*(1-τ))^q
  have hn : 0 < N := pow_pos (mul_pos (Nat.cast_pos.mpr (hs.start.trans_le hs.stop))
    (sub_pos.mpr hs.loss.2)) _
  have hc : 0 < C := outsideFactor_pos _ _ _ _ _ _ _
  have hp : 0 < partition F 1 := partition_pos _ _
  have hf (π : Fin m ≃ V) : 0 ≤ f π := mul_nonneg hc.le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hd' : N*(∑ π ∈ A, exteriorWeight Δ q L π) ≤ ∑ π, f π := by
    exact assignment_move _ (block m q) a T _ f N (exteriorWeight_nonneg _ _ _) hf
      (cheap_count hd.model hs) (fun _ ha _ hl hc => moved_weight hd hs ha hl hc)
  have hY : mean F 1 Y ≤ visitCost m D L α*exposureCost m D k q L γ :=
    movingTilt_bound (pins_order (hs.start.trans_le hs.stop) hd.model hs.tail) hd.model hs a
  unfold f at hd'
  rw [←mul_sum,partition_mean F Y] at hd'
  apply le_of_mul_le_mul_left _ hn
  refine (hd'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hp.le)
    hc.le)).trans_eq ?_
  have he : moveCost m D k q L α γ δ τ =
      C*visitCost m D L α*exposureCost m D k q L γ/N := by
    unfold moveCost C outsideFactor exposureCost N
    simp only [Real.exp_add]
    ring
  change _ = N*(partition F 1*moveCost m D k q L α γ δ τ)
  rw [he]
  field_simp

private theorem covering_sum {X I : Type} [Fintype I] (A : Finset X) (B : I → Finset X)
    (f : X → ℝ) (C : ℝ) (hf : ∀ x, 0 ≤ f x)
    (hc : ∀ x ∈ A, ∃ i, x ∈ B i) (hb : ∀ i, ∑ x ∈ B i, f x ≤ C) :
    ∑ x ∈ A, f x ≤ Fintype.card I*C := by
  calc
    _ ≤ ∑ x ∈ A, ∑ i, (if x ∈ B i then f x else 0) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨i,hi⟩ := hc x hx
      refine le_trans ?_ (single_le_sum (f:=fun j => if x ∈ B j then f x else 0)
        (fun j _ => by split; exact hf _; exact le_rfl) (mem_univ i))
      rw [ite_eq_left hi]
    _ ≤ ∑ _ : I, C := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => le_trans ?_ (hb i)
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2)
        (fun x _ _ => hf x)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]

/-- Sum over bijections from the terminal ranks to their prescribed set. -/
theorem exteriorFiber {V : Type} [Fintype V] {m D k q : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {L α γ δ τ : ℝ} (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (I : Finset V) (hi : I.card = q) :
    (∑ π ∈ univ.filter (fun π : Fin m ≃ V => sites (block m) π q = I),
        exteriorWeight Δ q L π) ≤
      q.factorial * (partition (orderGain m k (block m) Δ) 1 *
        moveCost m D k q L α γ δ τ) := by
  let U := block m q
  have hu : Fintype.card U = q := by simp [U,(block_windows _).1 _ hs.stop]
  have hv : Fintype.card I = q := by simp [hi]
  have hc : Fintype.card (U ≃ I) = q.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hu.trans hv.symm)),hu]
  let π₀ := Classical.arbitrary (Fin m ≃ V)
  let a (e : U ≃ I) (i : Fin m) := if h : i ∈ U then (e ⟨i,h⟩).val else π₀ i
  let B (e : U ≃ I) := assigned (fun σ : Fin m ≃ V => σ) U (a e)
  rw [←hc]
  refine covering_sum _ B _ _ (exteriorWeight_nonneg _ _ _) ?_
    (fun e => exteriorAssignment hd hs (a e))
  intro π hπ
  have hh := (mem_filter.mp hπ).2
  have he (i : Fin m) : i ∈ U ↔ π i ∈ I := by
    rw [←hh,sites_mem,π.symm_apply_apply]
  let e : U ≃ I := Equiv.subtypeEquiv π he
  refine ⟨e,?_⟩
  simp only [B,assigned,mem_filter,mem_univ,true_and]
  intro i h
  simp [a,h,e]

end RankTilt
