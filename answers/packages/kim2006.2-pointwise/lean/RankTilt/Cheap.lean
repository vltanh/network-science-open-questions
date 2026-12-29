module

public import RankTilt.Secant

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t k q : ℕ}
variable {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
variable {π : Fin m ≃ V} {L α γ δ τ : ℝ} {σ : Equiv.Perm (Fin m)}

def costly (k : ℕ) (charge : Finset V → V → ℝ) (δ : ℝ) (π : Fin m ≃ V) : Finset (Fin m) :=
  univ.filter fun i => δ < blockerWeight m k (block m) charge π (π i)

def cheap (k q : ℕ) (charge : Finset V → V → ℝ) (δ : ℝ) (π : Fin m ≃ V) : Finset (Fin m) :=
  (block m q ∪ costly k charge δ π)ᶜ

omit [Fintype V] in
theorem cheap_spec {i : Fin m} (hi : i ∈ cheap k q charge δ π) :
    i ∉ block m q ∧ blockerWeight m k (block m) charge π (π i) ≤ δ := by
  simpa only [cheap,costly,mem_compl,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] using hi

theorem cheap_count (hd : interactionModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (π : Fin m ≃ V) :
    ((m:ℝ)*(1-τ))^q ≤ ((choices (block m q) (cheap k q charge δ π)).card:ℝ) := by
  let A := costly k charge δ π
  let T := cheap k q charge δ π
  have hc : (A.card:ℝ)*δ ≤ 2*D*harmonicTail m k := by
    calc
      _ = ∑ _ ∈ A, δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, blockerWeight m k (block m) charge π (π i) :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, blockerWeight m k (block m) charge π (π i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A)
          (fun _ _ _ => blockerWeight_nonneg hd _ _ _ _ _)
      _ ≤ _ := by rw [Equiv.sum_comp π]; exact blockerWeight_total (block_windows m) k hd π
  have hb : 2*(q:ℝ)+A.card ≤ m*τ := by
    apply le_of_mul_le_mul_right _ hs.cheap
    linarith [hs.choice]
  have ht : m ≤ T.card + (q+A.card) := by
    have hh := card_compl_add_card (block m q ∪ A)
    have hh' := card_union_le (block m q) A
    rw [(block_windows _).1 _ hs.stop] at hh'
    rw [Fintype.card_fin] at hh
    change T.card + _ = m at hh
    omega
  have hu : (m:ℝ)*(1-τ) ≤ (T.card:ℝ)-q := by
    have h : (m:ℝ) ≤ T.card + ((q:ℝ)+A.card) := by exact_mod_cast ht
    linarith
  rw [choices_size,(block_windows _).1 _ hs.stop]
  have hn : 0 ≤ (m:ℝ)*(1-τ) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs.loss.2.le)
  have hq : q ≤ T.card := Nat.cast_le (α:=ℝ) |>.mp (sub_nonneg.mp (hn.trans hu))
  rw [←Nat.cast_sub hq] at hu
  refine (pow_le_pow_left₀ hn hu q).trans ?_
  have h : (T.card-q)^q ≤ T.card.descFactorial q :=
    (Nat.pow_le_pow_left (show T.card-q ≤ T.card+1-q by omega) q).trans
      (Nat.pow_sub_le_descFactorial T.card q)
  exact_mod_cast h

omit [Fintype V] in
private theorem lands_back {U : Finset (Fin m)} (hl : localized U σ)
    (hs : ∀ i ∈ U, σ i ∉ U) {i : Fin m} (hi : i ∈ U) : σ (σ i) ∈ U := by
  by_contra hn
  have hx : ∀ j ∈ U, σ j ≠ σ (σ i) :=
    fun j hj he => hs i hi (σ.injective he ▸ hj)
  have he := σ.injective (hl _ hn hx)
  exact hs i hi (show σ i ∈ U by rw [σ.injective he]; exact hi)

omit [Fintype V] in
theorem exterior_changes (ht : q ≤ t)
    (hl : localized (block m q) σ) (hd : ∀ i ∈ block m q, σ i ∈ cheap k q charge δ π) :
    (sites (block m) π t \ sites (block m) π q ⊆ sites (block m) (σ.symm.trans π) t) ∧
    (sites (block m) (σ.symm.trans π) t \ sites (block m) π t ⊆
      (block m q).map (σ.trans π).toEmbedding) := by
  have hu := (block_windows m).2 ht
  constructor
  · intro v hv
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hv
    rw [sites_mem] at hi hn ⊢
    change σ (π.symm v) ∈ _
    by_cases he : σ (π.symm v) = π.symm v
    · exact he.symm ▸ hi
    obtain ⟨j,hj,hje⟩ := (localized_move hl he).resolve_left hn
    rw [←hje]
    exact hu (lands_back hl (fun i h => (cheap_spec (hd i h)).1) hj)
  intro v hv
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hv
  rw [sites_mem] at hi hn
  change σ (π.symm v) ∈ _ at hi
  have he : σ (π.symm v) ≠ π.symm v := fun h => hn (h ▸ hi)
  obtain ⟨j,hj,hje⟩ := (localized_move hl he).resolve_left (fun h => hn (hu h))
  exact mem_map.mpr ⟨j,hj,by simp [hje]⟩

end RankTilt
