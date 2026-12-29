module

public import RankTilt.Obstruction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m ℓ t : ℕ} [Nonempty (Fin m ≃ V)]
variable {H L R : V → Finset V} {a b : ℝ}

theorem pair_offset (h : pairModel (2*ℓ) H) (hr : pairRegime m (2*ℓ) a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 m) (i j : V) (hn : i ≠ j) :
    |offset (pairExponent m H a) b (fun π => centredSite π t i * centredSite π t j) +
      b*a*tie H i j * kernel m t| ≤
       2 * ((t:ℝ)/m)^2 * pairError m (2*ℓ) t a := by
  have h₁ := pairDrift h hr hb t ht i j hn
  have h₂ := pairDrift h hr (b:=0) ⟨le_rfl,zero_le_one⟩ t ht i j hn
  unfold offset
  simp only [zero_mul,add_zero] at h₂
  rw [sub_add_eq_add_sub]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem adjacent_mean (h : pairModel (2*ℓ) H) (hr : pairRegime m (2*ℓ) a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 m) :
    |mean (pairExponent m H a) b (pairComponent H t) +
      b*a*(m*ℓ) * kernel m t| ≤
       (m*ℓ) * ((t:ℝ)/m)^2 * pairError m (2*ℓ) t a := by
  let F := pairExponent m H a
  let Y := fun i j (π : Fin m ≃ V) => centredSite π t i * centredSite π t j
  let r := ((t:ℝ)/m)^2 * pairError m (2*ℓ) t a
  let u := b*a*kernel m t
  have hc : Fintype.card V = m := regime_card
  have hh (i : V) (j) (hj : j ∈ H i) : |mean F b (Y i j) + u| ≤ r := by
    have he := pairDrift h hr hb t ht i j (by intro he; subst j; exact h.2.1 i hj)
    rw [tie,ite_eq_left hj,mul_one] at he
    exact he
  have hh' (i : V) : |∑ j ∈ H i, (mean F b (Y i j) + u)| ≤ (2*ℓ:ℕ)*r := by
    rw [← h.1 i]
    exact sum_abs_bound _ (hh i)
  have hs := sum_abs_bound univ (fun i _ => hh' i)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hc,h.1,Nat.cast_mul,
    Nat.cast_ofNat] at hs
  have he : mean F b (pairComponent H t) = (∑ i, ∑ j ∈ H i, mean F b (Y i j))/2 := by
    unfold Y pairComponent
    simp only [mean_div,mean_sum]
  rw [he]
  unfold r u at hs
  rw [abs_le] at hs ⊢
  constructor
  · linear_combination hs.1/2
  · linear_combination hs.2/2

theorem adjacent_offset (h : pairModel (2*ℓ) H) (hr : pairRegime m (2*ℓ) a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 m) :
    |offset (pairExponent m H a) b (pairComponent H t) +
      b*a*(m*ℓ) * kernel m t| ≤
       2 * (m*ℓ) * ((t:ℝ)/m)^2 * pairError m (2*ℓ) t a := by
  have h₁ := adjacent_mean h hr hb ht
  have h₂ := adjacent_mean h hr (b:=0) ⟨le_rfl,zero_le_one⟩ ht
  unfold offset
  simp only [zero_mul,add_zero] at h₂
  rw [sub_add_eq_add_sub]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit [Fintype V] in
theorem pairSplit.distinct (h : pairSplit ℓ H L R) {u i j : V}
    (hi : i ∈ L u) (hj : j ∈ R u) : i ≠ j ∧ i ≠ u ∧ j ≠ u := by
  obtain ⟨_,_,hd,he,_⟩ := h.2 u
  have hi' : i ∈ H u := by rw [he]; exact mem_union_left _ hi
  have hj' : j ∈ H u := by rw [he]; exact mem_union_right _ hj
  exact ⟨fun h => disjoint_left.mp hd hi (h.symm ▸ hj),
    fun h' => h.1.2.1 u (h' ▸ hi'), fun h' => h.1.2.1 u (h' ▸ hj')⟩

theorem outer_offset (h : pairSplit ℓ H L R) (hr : pairRegime m (2*ℓ) a)
    (ht : t ∈ Ioc 0 m) :
    |offset (pairExponent m H a) 1 (outerComponent L R t)| ≤
      a*(m*ℓ)*kernel m t + 2 * m * (ℓ:ℝ)^2 * ((t:ℝ)/m)^2 * pairError m (2*ℓ) t a := by
  let F := pairExponent m H a
  let Y := fun i j (π : Fin m ≃ V) => centredSite π t i * centredSite π t j
  let r := 2 * ((t:ℝ)/m)^2 * pairError m (2*ℓ) t a
  let u := a*kernel m t
  have hc : Fintype.card V = m := regime_card
  have hn := hr.2.2.1
  have hk := (kernel_upper ((mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2) (mem_Ioc.mp ht).2).1
  have hu : 0 ≤ u := mul_nonneg hn hk
  have hs (v i : V) (hi : i ∈ L v) : |∑ j ∈ R v, offset F 1 (Y i j)| ≤
      (ℓ:ℝ)*r + u := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ R v, (r + u * tie H i j) := by
        refine sum_le_sum (fun j hj => ?_)
        have h₁ := pair_offset h.1 hr (b:=1) ⟨zero_le_one,le_rfl⟩ ht i j
          (h.distinct hi hj).1
        rw [one_mul,mul_right_comm] at h₁
        have h₂ : 0 ≤ u * tie H i j := mul_nonneg hu (tie_bounds _ _ _).1
        have hh := abs_decompose (offset F 1 (Y i j)) (-(u*tie H i j))
        rw [sub_neg_eq_add,abs_neg,abs_of_nonneg h₂] at hh
        exact hh.trans (add_le_add h₁ le_rfl)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,(h.2 v).2.1,← mul_sum]
        exact add_le_add le_rfl (mul_le_of_le_one_right hu ((h.2 v).2.2.2.2 i hi))
  have hs' (v : V) : |∑ i ∈ L v, ∑ j ∈ R v, offset F 1 (Y i j)| ≤
      (ℓ:ℝ)*(ℓ*r+u) :=
    (sum_abs_bound _ (hs v)).trans_eq (by rw [(h.2 v).1])
  unfold outerComponent
  simp only [offset_sum]
  apply (sum_abs_bound univ (fun v _ => hs' v)).trans_eq
  rw [card_univ,hc]
  unfold u r
  ring


theorem triple_offset (h : pairSplit ℓ H L R) (hr : pairRegime m (2*ℓ) a)
    (ht : t ∈ Ioc 0 m) :
    |offset (pairExponent m H a) 1 (tripleComponent L R t)| ≤
      2 * m * (ℓ:ℝ)^2 * ((t:ℝ)/m)^3 * pairError m (2*ℓ) t a := by
  let F := pairExponent m H a
  let Y := fun u i j (π : Fin m ≃ V) => centredSite π t i * centredSite π t j * centredSite π t u
  let r := 2 * ((t:ℝ)/m)^3 * pairError m (2*ℓ) t a
  have hc : Fintype.card V = m := regime_card
  have hh (u i : V) (hi : i ∈ L u) (j : V) (hj : j ∈ R u) :
      |offset F 1 (Y u i j)| ≤ r := by
    obtain ⟨h₁,h₂,h₃⟩ := h.distinct hi hj
    have h' (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :=
      tripleDrift h.1 hr hb t ht i j u h₁ h₂ h₃
    exact (abs_sub _ _).trans ((add_le_add (h' _ ⟨zero_le_one,le_rfl⟩)
      (h' _ ⟨le_rfl,zero_le_one⟩)).trans_eq (by unfold r; ring))
  have hs (u i : V) (hi : i ∈ L u) : |∑ j ∈ R u, offset F 1 (Y u i j)| ≤
      (ℓ:ℝ)*r := (sum_abs_bound _ (hh u i hi)).trans_eq (by rw [(h.2 u).2.1])
  have hs' (u : V) : |∑ i ∈ L u, ∑ j ∈ R u, offset F 1 (Y u i j)| ≤
      (ℓ:ℝ)*(ℓ*r) := (sum_abs_bound _ (hs u)).trans_eq (by rw [(h.2 u).1])
  unfold tripleComponent
  simp only [offset_sum]
  apply (sum_abs_bound univ (fun u _ => hs' u)).trans_eq
  rw [card_univ,hc]
  unfold r
  ring


theorem obstruction_offset (F : (Fin m ≃ V) → ℝ)
    (h : pairSplit ℓ H L R) (ht : t ∈ Ioc 0 m) :
    let p := (t:ℝ)/m
    offset F 1 (obstruction H L R t) =
      (1-2*ℓ*p) * offset F 1 (pairComponent H t) +
        (1-p) * offset F 1 (outerComponent L R t) - offset F 1 (tripleComponent L R t) := by
  have hm : 0 < m := (mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2
  change offset F 1 (fun π => obstruction H L R t π) = _
  simp only [obstructionExpansion h hm (mem_Ioc.mp ht).2,offset_sub,offset_add,offset_scale,
    offset_const,mul_zero,zero_add]

theorem live_pairs_offset (F : (Fin m ≃ V) → ℝ) (b : ℝ)
    (h : pairModel (2*ℓ) H) (ht : t ∈ Ioc 0 m) :
    offset F b (livePairs H t) = offset F b (pairComponent H t) := by
  have hm : 0 < m := (mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2
  change offset F b (fun π => livePairs H t π) = _
  simp only [live_pairs_expand h _ hm (mem_Ioc.mp ht).2,offset_add,offset_const,add_zero]


end RankTilt
