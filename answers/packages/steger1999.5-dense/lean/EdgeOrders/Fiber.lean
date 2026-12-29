module

public import EdgeOrders.RankPaths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {E : Type} [DecidableEq E] {G I J : Finset E}

theorem mem_fiber (π : Fin G.card ≃ ↥G) :
    π ∈ fiber G I ↔ residualSet π I.card = I := by simp [fiber]

private theorem fiber_card_le (hi : I ⊆ G) (hj : J ⊆ G) (hc : I.card = J.card) :
    (fiber G I).card ≤ (fiber G J).card := by
  let h : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simpa using hc)
  let f : ↥I → ↥G := fun e => ⟨e.val, hi e.property⟩
  let g : ↥I → ↥G := fun e => ⟨(h e).val, hj (h e).property⟩
  have hf : Function.Injective f := fun _ _ a => Subtype.ext (congrArg (fun z : ↥G => z.val) a)
  have hg : Function.Injective g :=
    fun _ _ a => h.injective (Subtype.ext (congrArg (fun z : ↥G => z.val) a))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let shift := Equiv.equivCongr (Equiv.refl (Fin G.card)) σ
  apply card_le_card_of_injOn shift _ shift.injective.injOn
  intro π hπ
  rw [mem_coe,mem_fiber] at hπ ⊢
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by rw [residual_card _ (card_le_card hj)])
  intro e he
  obtain ⟨i,hi'⟩ := h.surjective ⟨e,he⟩
  have hfi := (residual_mem π I.card (f i)).mp (by rw [hπ]; exact i.property)
  rw [← hc]
  have hm : (σ (f i)).val ∈ residualSet (shift π) I.card := by
    rw [residual_mem]
    change (π.symm (σ.symm (σ (f i)))).val < I.card
    rwa [σ.symm_apply_apply]
  rw [hσ] at hm
  simpa [g,hi'] using hm

/-- The mass of a terminal set depends only on its size. -/
theorem fiberCard {E : Type} [DecidableEq E] (G I : Finset E) (hi : I ⊆ G) :
    (fiber G I).card = I.card.factorial * (G.card-I.card).factorial := by
  have hq := card_le_card hi
  let r := fun π : Fin G.card ≃ ↥G => residualSet π I.card
  have hr : ∀ π ∈ univ, r π ∈ powersetCard I.card G :=
    fun π _ => mem_powersetCard.mpr ⟨residual_subset π _,residual_card π hq⟩
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  apply Nat.mul_left_cancel (Nat.choose_pos hq)
  rw [← mul_assoc _ (Nat.factorial _), Nat.choose_mul_factorial_mul_factorial hq]
  calc
    _ = ∑ _ ∈ powersetCard I.card G, (fiber G I).card := by
      rw [sum_const, card_powersetCard, smul_eq_mul]
    _ = ∑ J ∈ powersetCard I.card G, ∑ _π ∈ univ.filter (fun π => r π = J), 1 := by
      refine sum_congr rfl (fun J hj => ?_)
      obtain ⟨hsub,heq⟩ := mem_powersetCard.mp hj
      have h := le_antisymm (fiber_card_le hi hsub heq.symm) (fiber_card_le hsub hi heq)
      rw [h]
      simp [fiber,r,heq]
    _ = _ := by
      rw [sum_fiberwise_of_maps_to hr]
      simp [Fintype.card_equiv e]

theorem fiber_pos (hi : I ⊆ G) : 0 < (fiber G I).card := by
  rw [fiberCard G I hi]
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

omit [DecidableEq E] in
private theorem residual_eq_first {m t : ℕ} (π ρ : Fin m ≃ ↥G) (ht : t ≤ m)
    (h : ∀ i : Fin m, i.val < t → π i = ρ i) : residualSet π t = residualSet ρ t := by
  apply eq_of_subset_of_card_le _ (by rw [residual_card π ht, residual_card ρ ht])
  intro e he
  let a : ↥G := ⟨e,residual_subset _ _ he⟩
  have hp := (residual_mem π t a).mp he
  have hh := h _ hp
  rw [π.apply_symm_apply] at hh
  exact (residual_mem ρ t a).mpr (by rwa [ρ.symm_apply_eq.mpr hh])

private theorem shift_next {t : ℕ} (hq : I.card ≤ t) (ht : t < G.card)
    (f : Finset E → ℝ) (i : Fin G.card) (hi : i ∈ (ranks G.card t)ᶜ) :
    (∑ π ∈ fiber G I, f (insert (π i).val (residualSet π t))) =
      ∑ π ∈ fiber G I, f (residualSet π (t+1)) := by
  let j : Fin G.card := ⟨t,ht⟩
  let σ := Equiv.swap j i
  let shift : Equiv.Perm (Fin G.card ≃ ↥G) := Equiv.equivCongr σ.symm (Equiv.refl _)
  have hfix (π : Fin G.card ≃ ↥G) (q : ℕ) (hq : q ≤ t) :
      residualSet π q = residualSet (shift π) q := by
    refine residual_eq_first _ _ (hq.trans ht.le) (fun k hk => ?_)
    have hki : k ≠ i := fun h => (mem_compl.mp hi)
      ((ranks_mem _).mpr (h ▸ hk.trans_le hq))
    have hkj : k ≠ j := fun h => hk.not_ge (show q ≤ k.val from h.symm ▸ hq)
    change π k = π (Equiv.swap j i k)
    rw [Equiv.swap_apply_of_ne_of_ne hkj hki]
  refine sum_equiv shift (fun π => by rw [mem_fiber,mem_fiber,hfix π _ hq]) (fun π _ => ?_)
  have hij : π i = shift π j := by
    change π i = π (Equiv.swap j i j)
    simp
  rw [hfix π _ le_rfl, hij]
  unfold residualSet project
  rw [ranks_succ ht, map_insert, map_insert]
  rfl

private theorem remaining {t : ℕ} (π : Fin G.card ≃ ↥G) (f : E → ℝ) :
    (∑ e ∈ G \ residualSet π t, f e) =
      ∑ i ∈ (ranks G.card t)ᶜ, f (π i).val := by
  symm
  refine sum_bij (fun i _ => (π i).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_sdiff.mpr ⟨(π i).property, by simpa [residual_mem, ranks_mem] using hi⟩
  · exact fun i _ j _ h => π.injective (Subtype.ext h)
  · intro e he
    obtain ⟨he',hn⟩ := mem_sdiff.mp he
    let a : ↥G := ⟨e,he'⟩
    exact ⟨π.symm a,mem_compl.mpr (fun h => hn ((residual_mem π _ a).mpr
      ((ranks_mem _).mp h))),by rw [π.apply_symm_apply]⟩

/-- The next edge is uniform on the unrevealed edges given the terminal set. -/
theorem extendFiber {E : Type} [DecidableEq E] (G I : Finset E) (t : ℕ)
    (hq : I.card ≤ t) (ht : t < G.card) (f : Finset E → ℝ) :
    (G.card-t:ℝ) * conditioned G I (fun π => f (residualSet π (t+1))) =
      conditioned G I (fun π => ∑ e ∈ G \ residualSet π t,
        f (insert e (residualSet π t))) := by
  unfold conditioned
  rw [← mul_div_assoc]
  congr 1
  symm
  calc
    _ = ∑ π ∈ fiber G I, ∑ i ∈ (ranks G.card t)ᶜ,
        f (insert (π i).val (residualSet π t)) := by
      refine sum_congr rfl (fun π _ => remaining π (fun e => f (insert e (residualSet π t))))
    _ = ∑ _i ∈ (ranks G.card t)ᶜ, ∑ π ∈ fiber G I, f (residualSet π (t+1)) := by
      rw [sum_comm]
      exact sum_congr rfl (fun i hi => shift_next hq ht f i hi)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, ranks_card ht.le,
        Nat.cast_sub ht.le]


end EdgeOrders
