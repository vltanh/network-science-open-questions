module

public import EdgeOrders.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {E : Type} {G : Finset E} {m q t : ℕ}

theorem ranks_mem (i : Fin m) : i ∈ ranks m t ↔ i.val < t := by simp [ranks]

theorem ranks_mono (m : ℕ) : Monotone (ranks m) :=
  fun _ _ h _ hi => (ranks_mem _).mpr (((ranks_mem _).mp hi).trans_le h)

theorem ranks_zero (m : ℕ) : ranks m 0 = ∅ := by ext; simp [ranks]

theorem ranks_top (m : ℕ) : ranks m m = univ := by ext; simp [ranks]

theorem ranks_succ (h : q < m) : ranks m (q+1) = insert (⟨q,h⟩ : Fin m) (ranks m q) := by
  ext i
  simp only [ranks_mem, mem_insert, Fin.ext_iff]
  omega

theorem ranks_card (ht : t ≤ m) : (ranks m t).card = t := by
  induction t with
  | zero => simp [ranks_zero]
  | succ t ih =>
    have hp : t < m := ht
    have hn : (⟨t,hp⟩ : Fin m) ∉ ranks m t := by simp [ranks_mem]
    rw [ranks_succ hp, card_insert_of_notMem hn, ih hp.le]

theorem project_card (G : Finset E) (S : Finset ↥G) : (project G S).card = S.card :=
  card_map _

theorem project_mem (G : Finset E) (S : Finset ↥G) (e : ↥G) :
    e.val ∈ project G S ↔ e ∈ S := by
  unfold project
  exact mem_map' (Function.Embedding.subtype (· ∈ G))

theorem project_subset (G : Finset E) (S : Finset ↥G) : project G S ⊆ G := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  exact i.property

theorem project_univ (G : Finset E) : project G univ = G := by
  refine eq_of_subset_of_card_le (project_subset G _) ?_
  simp [project_card]

theorem project_sum {A : Type} [AddCommMonoid A] (G : Finset E) (S : Finset ↥G)
    (f : E → A) : ∑ e ∈ project G S, f e = ∑ i ∈ S, f i.val := by
  rw [project, sum_map]
  rfl

theorem residual_card (π : Fin m ≃ ↥G) (ht : t ≤ m) : (residualSet π t).card = t := by
  rw [residualSet, project_card, card_map, ranks_card ht]

theorem residual_subset (π : Fin m ≃ ↥G) (t : ℕ) : residualSet π t ⊆ G := project_subset _ _

theorem residual_zero (π : Fin m ≃ ↥G) : residualSet π 0 = ∅ := by
  simp [residualSet, ranks_zero, project]

theorem residual_top (π : Fin m ≃ ↥G) : residualSet π m = G := by
  apply eq_of_subset_of_card_le (residual_subset _ _)
  rw [residual_card π le_rfl]
  have h := Fintype.card_congr π
  simpa using h.ge

theorem residual_mem (π : Fin m ≃ ↥G) (t : ℕ) (e : ↥G) :
    e.val ∈ residualSet π t ↔ (π.symm e).val < t := by
  rw [residualSet, project_mem, mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact (ranks_mem _).mp hi
  · intro h
    exact ⟨π.symm e, (ranks_mem _).mpr h, π.apply_symm_apply _⟩

theorem residual_eq (π ρ : Fin m ≃ ↥G) (t : ℕ)
    (h : ∀ i : Fin m, t ≤ i.val → π i = ρ i) : residualSet π t = residualSet ρ t := by
  have he (e : ↥G) : (π.symm e).val < t ↔ (ρ.symm e).val < t := by
    rw [← not_le, ← not_le]
    apply not_congr
    constructor
    · intro ht
      have hh := h _ ht
      rw [π.apply_symm_apply] at hh
      rwa [ρ.symm_apply_eq.mpr hh]
    · intro ht
      have hh := h _ ht
      rw [ρ.apply_symm_apply] at hh
      rwa [π.symm_apply_eq.mpr hh.symm]
  ext e
  by_cases hg : e ∈ G
  · exact (residual_mem π t ⟨e,hg⟩).trans ((he _).trans (residual_mem ρ t ⟨e,hg⟩).symm)
  · exact iff_of_false (fun h => hg (residual_subset _ _ h)) (fun h => hg (residual_subset _ _ h))

theorem residual_sum_ranks {A : Type} [AddCommMonoid A] (π : Fin m ≃ ↥G)
    (t : ℕ) (f : E → A) :
    (∑ e ∈ residualSet π t, f e) = ∑ i ∈ ranks m t, f (π i).val := by
  rw [residualSet, project_sum, sum_map]
  rfl

variable [DecidableEq E]

theorem residual_erase (π : Fin m ≃ ↥G) (hq : q < m) :
    (residualSet π (q+1)).erase (π ⟨q,hq⟩).val = residualSet π q := by
  have hn : (π ⟨q,hq⟩).val ∉ residualSet π q := by simp [residual_mem]
  have he : residualSet π (q+1) = insert (π ⟨q,hq⟩).val (residualSet π q) := by
    unfold residualSet project
    rw [ranks_succ hq, map_insert, map_insert]
    rfl
  rw [he, erase_insert hn]

private theorem exchange_last (hq : q < m) (W : (Fin m ≃ ↥G) → ℝ)
    (he : exterior (q+1) W) (f : Finset E → ℝ) (i : Fin m) (hi : i ∈ ranks m (q+1)) :
    (∑ π, W π * f ((residualSet π (q+1)).erase (π i).val)) =
    ∑ π, W π * f (residualSet π q) := by
  let j : Fin m := ⟨q,hq⟩
  let σ := Equiv.swap j i
  let e : Equiv.Perm (Fin m ≃ ↥G) := Equiv.equivCongr σ.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ (fun π => ?_)
  have hfix : ∀ k : Fin m, q+1 ≤ k.val → π k = e π k := by
    intro k hk
    have hki : k ≠ i := fun h => ((ranks_mem _).mp hi).not_ge (h ▸ hk)
    have hkj : k ≠ j := fun h => (Nat.not_succ_le_self q) (show q+1 ≤ j.val from h ▸ hk)
    change π k = π (Equiv.swap j i k)
    rw [Equiv.swap_apply_of_ne_of_ne hkj hki]
  have hij : π i = e π j := by
    change π i = π (Equiv.swap j i j)
    simp
  rw [he π (e π) hfix, residual_eq π (e π) _ hfix, hij, residual_erase (e π) hq]

private theorem remove_last (hq : q < m) (w : Finset E → ℝ)
    (W : (Fin m ≃ ↥G) → ℝ) (he : exterior (q+1) W) :
    (∑ π, W π * orderSum (fun S _ => w S) (residualSet π (q+1))) =
    (q+1 : ℝ) * ∑ π, (W π * w (residualSet π (q+1))) *
      orderSum (fun S _ => w S) (residualSet π q) := by
  let W' := fun π => W π * w (residualSet π (q+1))
  let f := orderSum (fun S (_ : E) => w S)
  have he' : exterior (q+1) W' := by
    intro π ρ h
    unfold W'
    rw [he π ρ h, residual_eq π ρ (q+1) h]
  calc
    _ = ∑ π, ∑ i ∈ ranks m (q+1), W' π * f ((residualSet π (q+1)).erase (π i).val) := by
      refine sum_congr rfl (fun π _ => ?_)
      have hn : (residualSet π (q+1)).Nonempty := card_pos.mp (by
        rw [residual_card π hq]
        omega)
      rw [orderSum_step _ hn, residual_sum_ranks, mul_sum]
      exact sum_congr rfl (fun i _ => (mul_assoc (W π) _ _).symm)
    _ = ∑ _ ∈ ranks m (q+1), ∑ π, W' π * f (residualSet π q) := by
      rw [sum_comm]
      exact sum_congr rfl (fun i hi => exchange_last hq W' he' f i hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ranks_card hq, Nat.cast_succ]

/-- Average the last q steps given the order of all earlier steps. -/
theorem terminalAverage {E : Type} [DecidableEq E] (G : Finset E) (m q : ℕ) (hq : q ≤ m)
    (w : Finset E → ℝ) (W : (Fin m ≃ ↥G) → ℝ) (he : exterior q W) :
    (q.factorial : ℝ) * (∑ π, W π * ∏ t ∈ Ioc 0 q, w (residualSet π t)) =
      ∑ π, W π * orderSum (fun S _ => w S) (residualSet π q) := by
  induction q generalizing W with
  | zero => simp [residual_zero, orderSum_empty]
  | succ q ih =>
    let W' := fun π => W π * w (residualSet π (q+1))
    have he' : exterior q W' := by
      intro π ρ h
      have hh : ∀ i : Fin m, q+1 ≤ i.val → π i = ρ i :=
        fun i hi => h i ((Nat.le_succ q).trans hi)
      unfold W'
      rw [he π ρ hh, residual_eq π ρ (q+1) hh]
    rw [remove_last hq w W he, ← ih (Nat.le_of_succ_le hq) W' he',
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]
    congr 2
    refine sum_congr rfl (fun π _ => ?_)
    rw [prod_Ioc_succ_top (Nat.zero_le _)]
    unfold W'
    ring

/-- The recurrence over successive deletions equals the sum over permutations. -/
theorem orderRanks {E : Type} [DecidableEq E] (G : Finset E) (m : ℕ)
    (hm : G.card = m) (w : Finset E → ℝ) :
    orderSum (fun S _ => w S) G =
      ∑ π : Fin m ≃ ↥G, ∏ t ∈ Ioc 0 m, w (residualSet π t) := by
  let e : Fin m ≃ ↥G := (Fintype.equivFinOfCardEq (by simpa using hm)).symm
  have hc : Fintype.card (Fin m ≃ ↥G) = m.factorial := by
    rw [Fintype.card_equiv e, Fintype.card_fin]
  have h := terminalAverage G m m le_rfl w (fun _ => 1) (by intro _ _ _; rfl)
  simp only [one_mul, residual_top, sum_const, nsmul_eq_mul, card_univ, hc] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) h).symm

variable {V : Type} [LinearOrder V] [Fintype V]

/-- The path comparison written as an exponential sum over the actual orders. -/
theorem likelihoodOrders (G : Finset (V × V)) (m : ℕ) (hg : simple G) (hm : G.card = m) :
    likelihood G G =
      ∑ π : Fin m ≃ ↥G, Real.exp (∑ t ∈ Ioc 0 m,
        -Real.log (1 - siteDeficit G ((ranks m t).map π.toEmbedding) / pairCount t)) := by
  rw [likelihood, orderRanks G m hm (fun S => pairCount S.card / available G S)]
  refine sum_congr rfl (fun π _ => ?_)
  rw [Real.exp_sum]
  refine prod_congr rfl (fun t ht => ?_)
  have hs := residual_subset π t
  have hn : (residualSet π t).Nonempty :=
    card_pos.mp ((mem_Ioc.mp ht).1.trans_eq (residual_card π (mem_Ioc.mp ht).2).symm)
  have hp := available_pos hg hs hn
  have hb : 0 < pairCount t := by
    have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
    unfold pairCount
    exact mul_pos (by linarith) (by linarith)
  have he : 1 - siteDeficit G ((ranks m t).map π.toEmbedding) / pairCount t =
      available G (residualSet π t) / pairCount t := by
    have hh := pairPartition G _ hg hs
    rw [residual_card π (mem_Ioc.mp ht).2] at hh
    change 1 - blocked G (residualSet π t) / pairCount t = _
    field_simp
    linarith
  rw [he, Real.exp_neg, Real.exp_log (div_pos hp hb), inv_div,
    residual_card π (mem_Ioc.mp ht).2]

end EdgeOrders
