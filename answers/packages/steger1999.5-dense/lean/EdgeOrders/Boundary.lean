module

public import EdgeOrders.Fiber

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {E : Type} [DecidableEq E] {G I J Q : Finset E} {e f : E}

omit [DecidableEq E] in
theorem residual_mono {m : ℕ} (π : Fin m ≃ ↥G) : Monotone (residualSet π) := by
  intro a b h e he
  let i : ↥G := ⟨e,residual_subset _ _ he⟩
  exact (residual_mem π b i).mpr (((residual_mem π a i).mp he).trans_le h)

theorem mem_boundary (he : e ∉ I) (π : Fin G.card ≃ ↥G) :
    π ∈ boundary G I e ↔ residualSet π I.card = I ∧
      residualSet π (I.card+1) = insert e I := by
  rw [boundary,mem_inter,mem_fiber,mem_fiber,card_insert_of_notMem he]

private theorem boundary_disjoint (hi : I ⊆ Q) (hj : J ⊆ Q)
    (he : e ∉ Q) (hf : f ∉ Q) (hn : I ≠ J ∨ e ≠ f) :
    Disjoint (boundary G I e) (boundary G J f) := by
  apply disjoint_left.mpr
  intro π hp hp'
  obtain ⟨hI,hI'⟩ := (mem_boundary (fun h => he (hi h)) π).mp hp
  obtain ⟨hJ,hJ'⟩ := (mem_boundary (fun h => hf (hj h)) π).mp hp'
  rcases lt_trichotomy I.card J.card with h|h|h
  · have hs := residual_mono π (show I.card+1 ≤ J.card from h)
    rw [hI',hJ] at hs
    exact he (hj (hs (mem_insert_self _ _)))
  · rw [h] at hI hI'
    have hij := hI.symm.trans hJ
    have hne := hn.resolve_left (not_not.mpr hij)
    have hh : insert e I = insert f J := hI'.symm.trans hJ'
    have he' : e ∈ insert f J := hh ▸ mem_insert_self e I
    exact he (hj ((mem_insert.mp he').resolve_left hne))
  · have hs := residual_mono π (show J.card+1 ≤ I.card from h)
    rw [hJ',hI] at hs
    exact hf (hi (hs (mem_insert_self _ _)))

theorem boundary_family (G Q : Finset E) (A : Finset (Finset E)) (ha : ∀ I ∈ A, I ⊆ Q)
    (w : (Fin G.card ≃ ↥G) → ℝ) (hw : ∀ π, 0 ≤ w π) :
    (∑ I ∈ A, ∑ e ∈ G \ Q, ∑ π ∈ boundary G I e, w π) ≤ ∑ π, w π := by
  let T := fun I => (G \ Q).biUnion (boundary G I)
  have hd : (↑A : Set _).PairwiseDisjoint T := by
    intro I hi J hj hne
    apply disjoint_left.mpr
    intro π hp hp'
    obtain ⟨e,he,hπ⟩ := mem_biUnion.mp hp
    obtain ⟨f,hf,hπ'⟩ := mem_biUnion.mp hp'
    exact disjoint_left.mp (boundary_disjoint (ha I hi) (ha J hj)
      (mem_sdiff.mp he).2 (mem_sdiff.mp hf).2 (Or.inl hne)) hπ hπ'
  have hd' (I) (hi : I ∈ A) : (↑(G \ Q) : Set _).PairwiseDisjoint (boundary G I) :=
    fun _ he _ hf hn => boundary_disjoint (ha I hi) (ha I hi)
      (mem_sdiff.mp he).2 (mem_sdiff.mp hf).2 (Or.inr hn)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (A.biUnion T))
    (fun π _ _ => hw π))
  rw [sum_biUnion hd]
  exact (sum_congr rfl (fun I hi => (sum_biUnion (f:=w) (hd' I hi)).symm)).le

private theorem boundary_rank (hi : I ⊆ G) (he : e ∈ G \ I) :
    I.card < G.card := by
  have h := card_le_card (insert_subset (mem_sdiff.mp he).1 hi)
  rwa [card_insert_of_notMem (mem_sdiff.mp he).2] at h

private theorem boundary_event (hi : I ⊆ G) (he : e ∈ G \ I) (π : Fin G.card ≃ ↥G) :
    π ∈ boundary G I e ↔ π ∈ fiber G (insert e I) ∧
      (π ⟨I.card,boundary_rank hi he⟩).val = e := by
  have hn := (mem_sdiff.mp he).2
  let i : Fin G.card := ⟨I.card,boundary_rank hi he⟩
  rw [mem_boundary hn,mem_fiber,card_insert_of_notMem hn]
  have hm : (π i).val ∈ residualSet π (I.card+1) := by simp [residual_mem,i]
  have hnm : (π i).val ∉ residualSet π I.card := by simp [residual_mem,i]
  constructor
  · rintro ⟨hI,hJ⟩
    rw [hI] at hnm
    rw [hJ] at hm
    exact ⟨hJ,(mem_insert.mp hm).resolve_right hnm⟩
  · rintro ⟨hJ,h⟩
    exact ⟨by rw [← residual_erase π (boundary_rank hi he),hJ,h,erase_insert hn],hJ⟩

private theorem force_boundary (hi : I ⊆ G) (he : e ∈ G \ I)
    (F : (Fin G.card ≃ ↥G) → ℝ) (hf : exterior (I.card+1) F) :
    (I.card+1:ℝ) * (∑ π ∈ boundary G I e, F π) =
    ∑ π ∈ fiber G (insert e I), F π := by
  let j : Fin G.card := ⟨I.card,boundary_rank hi he⟩
  let T := fiber G (insert e I)
  let R := ranks G.card (I.card+1)
  have ht : boundary G I e = T.filter (fun π => (π j).val = e) := by
    ext π
    rw [boundary_event hi he,mem_filter]
  have hs (i : Fin G.card) (hi' : i ∈ R) :
      (∑ π ∈ T, if (π i).val = e then F π else 0) =
      ∑ π ∈ boundary G I e, F π := by
    rw [ht,sum_filter]
    let σ := Equiv.swap j i
    let shift : Equiv.Perm (Fin G.card ≃ ↥G) := Equiv.equivCongr σ.symm (Equiv.refl _)
    have hfix (π : Fin G.card ≃ ↥G) (k : Fin G.card) (hk : I.card+1 ≤ k.val) :
        π k = shift π k := by
      have hki : k ≠ i := fun h => ((ranks_mem _).mp hi').not_ge (h ▸ hk)
      have hkj : k ≠ j := fun h => (Nat.not_succ_le_self I.card) (show I.card+1 ≤ j.val from h ▸ hk)
      change π k = π (Equiv.swap j i k)
      rw [Equiv.swap_apply_of_ne_of_ne hkj hki]
    refine sum_equiv shift ?_ ?_
    · intro π
      unfold T
      rw [mem_fiber,mem_fiber,card_insert_of_notMem (mem_sdiff.mp he).2,
        residual_eq π (shift π) _ (hfix π)]
    · intro π _
      have hh : π i = shift π j := by
        change π i = π (Equiv.swap j i j)
        simp
      rw [hh,hf π (shift π) (hfix π)]
  have hi' := boundary_rank hi he
  calc
    _ = ∑ _i ∈ R, ∑ π ∈ boundary G I e, F π := by
      rw [sum_const,nsmul_eq_mul,ranks_card hi',Nat.cast_succ]
    _ = ∑ i ∈ R, ∑ π ∈ T, if (π i).val = e then F π else 0 :=
      sum_congr rfl (fun i hi => (hs i hi).symm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun π hπ => ?_)
      let a : ↥G := ⟨e,(mem_sdiff.mp he).1⟩
      have hmem : π.symm a ∈ R := by
        rw [ranks_mem,← residual_mem,← card_insert_of_notMem (mem_sdiff.mp he).2,
          (mem_fiber π).mp hπ]
        exact mem_insert_self _ _
      rw [sum_eq_single_of_mem _ hmem]
      · rw [π.apply_symm_apply,ite_eq_left rfl]
      · intro i _ hne
        rw [ite_eq_right (fun h => hne (π.eq_symm_apply.mpr (Subtype.ext h)))]


/-- Average on orders with a prescribed next site after a terminal set. -/
theorem boundaryAverage {E : Type} [DecidableEq E] (G I : Finset E) (e : E)
    (hi : I ⊆ G) (he : e ∈ G \ I) (w : Finset E → ℝ) :
    ((I.card+1).factorial : ℝ) *
      (∑ π ∈ boundary G I e, ∏ t ∈ Ioc 0 G.card, w (residualSet π t)) =
    (∑ π ∈ fiber G (insert e I), ∏ t ∈ Ioc I.card G.card, w (residualSet π t)) *
      orderSum (fun S _ => w S) I := by
  let b := fun π : Fin G.card ≃ ↥G => ∏ t ∈ Ioc I.card G.card, w (residualSet π t)
  let W := fun π => if π ∈ boundary G I e then b π else 0
  have hb : exterior I.card b := by
    intro π ρ h
    refine prod_congr rfl (fun t ht => ?_)
    rw [residual_eq π ρ t (fun i hh => h i ((mem_Ioc.mp ht).1.le.trans hh))]
  have he' : exterior I.card W := by
    intro π ρ h
    have hh : π ∈ boundary G I e ↔ ρ ∈ boundary G I e := by
      rw [mem_boundary (mem_sdiff.mp he).2,mem_boundary (mem_sdiff.mp he).2,
        residual_eq π ρ _ h, residual_eq π ρ (I.card+1) (fun i hi => h i ((Nat.le_succ _).trans hi))]
    unfold W
    simp only [hh,hb π ρ h]
  have hw (f : (Fin G.card ≃ ↥G) → ℝ) :
      (∑ π, W π * f π) = ∑ π ∈ boundary G I e, b π * f π := by
    simp [W,ite_mul]
  have ht := terminalAverage G G.card I.card (card_le_card hi) w W he'
  rw [hw,hw] at ht
  have hb' : exterior (I.card+1) b :=
    fun π ρ h => by
      refine prod_congr rfl (fun t ht => ?_)
      rw [residual_eq π ρ t (fun i hh => h i (le_trans (mem_Ioc.mp ht).1 hh))]
  rw [← force_boundary hi he b hb', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    mul_assoc,mul_assoc]
  congr 1
  rw [sum_mul]
  convert ht using 1
  · congr 1
    refine sum_congr rfl (fun π _ => ?_)
    rw [mul_comm, prod_Ioc_consecutive _ (Nat.zero_le _) (card_le_card hi)]
  · refine sum_congr rfl (fun π hπ => ?_)
    rw [((mem_boundary (mem_sdiff.mp he).2 π).mp hπ).1]


end EdgeOrders
