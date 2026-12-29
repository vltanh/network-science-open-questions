module

public import RankTilt.Moments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {I V : Type} [Fintype I] [Fintype V]

theorem supported_extension (U : Finset I) (d : ↥U ↪ I) :
    ∃ σ : Equiv.Perm I, localized U σ ∧ ∀ i : ↥U, σ i = d i := by
  let p := fun i => i ∈ U ∨ i ∈ Set.range d
  let f := fun i : ↥U => (⟨i, Or.inl i.property⟩ : Subtype p)
  let g := fun i : ↥U => (⟨d i, Or.inr ⟨i, rfl⟩⟩ : Subtype p)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : Subtype p => v.val) h)
  have hg : Function.Injective g := fun _ _ h => d.injective (congrArg (fun v : Subtype p => v.val) h)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let σ : Equiv.Perm I := τ.extendDomain (Equiv.refl (Subtype p))
  have hσ (i : ↥U) : σ i = d i := by
    have e := τ.extendDomain_apply_image (Equiv.refl (Subtype p)) (f i)
    rw [hτ] at e
    exact e
  refine ⟨σ, ?_, hσ⟩
  intro i hi h
  apply τ.extendDomain_apply_not_subtype (Equiv.refl (Subtype p))
  rintro (hu | ⟨j, rfl⟩)
  · exact hi hu
  · exact h j j.property (hσ j)

/-- A fixed permutation extending each injection, supported on its domain and image. -/
def relocate (U : Finset I) (d : ↥U ↪ I) : Equiv.Perm I :=
  (supported_extension U d).choose

theorem relocate_apply (U : Finset I) (d : ↥U ↪ I) (i : ↥U) : relocate U d i = d i :=
  (supported_extension U d).choose_spec.2 i

theorem relocate_local (U : Finset I) (d : ↥U ↪ I) : localized U (relocate U d) :=
  (supported_extension U d).choose_spec.1

def relocation (U T : Finset I) (d : ↥U ↪ ↥T) : Equiv.Perm I :=
  relocate U (d.trans (Function.Embedding.subtype (· ∈ T)))

private theorem relocation_apply (U T : Finset I) (d : ↥U ↪ ↥T) (i : ↥U) :
    relocation U T d i = d i := relocate_apply _ _ _

/-- All relocations from U to a set of available ranks. -/
def choices (U T : Finset I) : Finset (Equiv.Perm I) :=
  univ.image (relocation U T)

theorem choices_size (U T : Finset I) :
    (choices U T).card = T.card.descFactorial U.card := by
  have hi : Function.Injective (relocation U T) := by
    intro d e h
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [← relocation_apply U T d i, h, relocation_apply]
  rw [choices, card_image_of_injective _ hi, card_univ, Fintype.card_embedding_eq]
  simp

theorem choices_spec (U T : Finset I) {σ : Equiv.Perm I} (h : σ ∈ choices U T) :
    localized U σ ∧ (∀ i ∈ U, σ i ∈ T) := by
  obtain ⟨d, -, rfl⟩ := mem_image.mp h
  refine ⟨relocate_local _ _, fun i hi => ?_⟩
  rw [show relocation U T d i = d ⟨i,hi⟩ from relocation_apply U T d ⟨i,hi⟩]
  exact (d ⟨i,hi⟩).property

theorem choices_unique (U T T' : Finset I) {σ τ : Equiv.Perm I} (h : σ ∈ choices U T)
    (h' : τ ∈ choices U T') (he : ∀ i ∈ U, σ i = τ i) : σ = τ := by
  obtain ⟨d, -, rfl⟩ := mem_image.mp h
  obtain ⟨e, -, rfl⟩ := mem_image.mp h'
  unfold relocation
  apply congrArg (relocate U)
  ext i
  have hi := he i i.property
  rw [relocation_apply, relocation_apply] at hi
  exact hi

/-- Recover the permutation and the initial order from the moved order. -/
theorem relocate_injective (U : Finset I) (a : I → V) (T : (I ≃ V) → Finset I) :
    Set.InjOn (fun p : (Σ _x : I ≃ V, Equiv.Perm I) => p.2.symm.trans p.1)
      ↑((assigned (fun σ : I ≃ V => σ) U a).sigma (fun x => choices U (T x))) := by
  rintro ⟨x,σ⟩ hx ⟨y,τ⟩ hy he
  obtain ⟨hx, hσ⟩ := mem_sigma.mp hx
  obtain ⟨hy, hτ⟩ := mem_sigma.mp hy
  simp only [assigned, mem_filter, mem_univ, true_and] at hx hy
  have hxe : ∀ i ∈ U, x i = a i := hx
  have hye : ∀ i ∈ U, y i = a i := hy
  change σ.symm.trans x = τ.symm.trans y at he
  have hp : σ = τ := by
    apply choices_unique U (T x) (T y) hσ hτ
    intro i hi
    apply (τ.symm.trans y).injective
    rw [← he, Equiv.trans_apply, Equiv.symm_apply_apply, he, Equiv.trans_apply,
      Equiv.symm_apply_apply, hxe _ hi, hye _ hi]
  subst τ
  have hxy : x = y := by
    ext i
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
      congrArg (fun p : I ≃ V => p (σ i)) he
  subst y
  rfl

theorem factorial_lower (n : ℕ) : ((n:ℝ) / Real.exp 1)^n ≤ (n.factorial : ℝ) := by
  have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg (α := ℝ) n) n
  rw [div_pow, ← Real.exp_natCast_mul, mul_one]
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hp).mp h

theorem choice_lower (m k n : ℕ) (hk : k ≤ n) (hn : m ≤ 4*n) :
    ((m : ℝ)/(8 * Real.exp 1)) ^ k ≤ (n.descFactorial k : ℝ) := by
  rcases le_total (2*k) n with h | h
  · have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hmn : m ≤ 8 * (n+1-k) := by omega
    have hmn' : (m:ℝ) ≤ 8 * ((n+1-k : ℕ) : ℝ) := by exact_mod_cast hmn
    have hle : (m:ℝ) / (8 * Real.exp 1) ≤ ((n+1-k : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (n+1-k)]
    refine (pow_le_pow_left₀ (by positivity) hle k).trans ?_
    exact_mod_cast Nat.pow_sub_le_descFactorial n k
  · have hmk : m ≤ 8 * k := by omega
    have hle : (m:ℝ) / (8 * Real.exp 1) ≤ (k:ℝ) / Real.exp 1 := by
      have hmk' : (m:ℝ) ≤ 8*k := by exact_mod_cast hmk
      field_simp
      linarith
    refine (pow_le_pow_left₀ (by positivity) hle k).trans ((factorial_lower k).trans ?_)
    rw [← Nat.descFactorial_self]
    exact Nat.cast_le.mpr (Nat.descFactorial_le _ hk)

private theorem strict_price {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (C Y : ℝ) (hy : pinFactor C m * Y ≤ q) :
    Real.exp (8*C*q + pinFactor C m * Y) <
      ((m:ℝ) / (8 * Real.exp 1)) ^ q * pinFactor C m ^ q := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hqp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h : ((m:ℝ) / (8 * Real.exp 1)) * pinFactor C m = Real.exp (8*C+2) := by
    unfold pinFactor
    rw [show 8*C+3 = 8*C+2 + 1 by ring, Real.exp_add]
    field_simp
  rw [← mul_pow, h, ← Real.exp_natCast_mul]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem price_exchange [Nonempty I] (F : (I ≃ V) → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (U : Finset I) (hu : U.Nonempty) (a : I → V)
    (T : (I ≃ V) → Finset I) (y : I → V → ℝ)
    (hy : ∀ i v, 0 ≤ y i v)
    (hs : pinFactor C (Fintype.card I) * (∑ i, ∑ v, y i v) ≤ U.card)
    (ht : ∀ π : I ≃ V, (∀ i ∈ U, π i = a i) →
      Fintype.card I ≤ 4*(T π).card ∧ U.card ≤ (T π).card ∧
      ∀ σ : Equiv.Perm I, localized U σ → (∀ i ∈ U, σ i ∈ T π) →
        F π - F (σ.symm.trans π) ≤ 8 * C * U.card +
          ∑ i, Real.log (1 + y i (π (σ.symm i)))) :
    exchanges (Equiv.Perm I) (fun σ : I ≃ V => σ) F (pinFactor C (Fintype.card I))
      (assigned (fun σ : I ≃ V => σ) U a) U.card := by
  refine ⟨fun π => choices U (T π), fun π σ => σ.symm.trans π,
    ((Fintype.card I:ℝ) / (8 * Real.exp 1)) ^ U.card, 8*C*U.card, y, by positivity,
    by positivity, hy, ?_, relocate_injective U a T, ?_,
    strict_price Fintype.card_pos (card_pos.mpr hu) C _ hs⟩
  · intro π hπ
    simp only [assigned, mem_filter, mem_univ, true_and] at hπ
    rw [choices_size]
    exact choice_lower _ _ _ (ht π hπ).2.1 (ht π hπ).1
  · intro π hπ σ hσ
    simp only [assigned, mem_filter, mem_univ, true_and] at hπ
    obtain ⟨hl,hd⟩ := choices_spec U (T π) hσ
    exact (ht π hπ).2.2 σ hl hd

/-- Uniform assignment estimates on the space of all orders, using the small-displacement price. -/
theorem pinBound {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    [Nonempty (I ≃ V)] (F : (I ≃ V) → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hd : displacementCost F C) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (U : Finset I) (a : I → V) :
    (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, tilted F b π) ≤
      pinFactor C (Fintype.card I) ^ U.card := by
  refine assignmentBound (Equiv.Perm I) (fun σ : I ≃ V => σ) F
    (pinFactor C (Fintype.card I)) (by unfold pinFactor; positivity) ?_ b hb U a
  intro J hj c
  by_cases h : 8*J.card ≤ Fintype.card I
  · obtain ⟨T, y, hy, hs, ht⟩ := hd.2 J hj h c
    refine price_exchange F C hc J hj c T y hy hs ?_
    intro π hπ
    obtain ⟨hm, -, he⟩ := ht π hπ
    refine ⟨hm, by omega, ?_⟩
    intro σ hl hσ
    have hcost := he σ hl hσ
    have hnonneg : 0 ≤ C * (J.card : ℝ) := by positivity
    linarith
  · refine price_exchange F C hc J hj c (fun _ => univ) (fun _ _ => 0)
      (fun _ _ => le_rfl) (by simp) ?_
    intro π _
    rw [card_univ]
    refine ⟨by omega, J.card_le_univ, ?_⟩
    intro σ _ _
    simp only [add_zero, Real.log_one, sum_const_zero]
    have hm : (Fintype.card I:ℝ) ≤ 8 * (J.card:ℝ) := by
      exact_mod_cast (le_of_not_ge h)
    linarith [(hd.1 π).2, (hd.1 (σ.symm.trans π)).1, mul_le_mul_of_nonneg_left hm hc]

end RankTilt
