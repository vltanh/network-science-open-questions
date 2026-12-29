module

public import EdgeOrders.RankPaths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {E : Type} [DecidableEq E] {G : Finset E} {t : ℕ}

theorem orderMean_const (G : Finset E) (c : ℝ) :
    orderMean (fun _π : Fin G.card ≃ ↥G => c) = c := by
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (by simp)).symm
  have hp : 0 < (G.card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [orderMean, sum_const, nsmul_eq_mul, card_univ, Fintype.card_equiv e,
    Fintype.card_fin, mul_div_cancel_left₀ _ hp.ne']

theorem orderMean_add (f g : (Fin G.card ≃ ↥G) → ℝ) :
    orderMean (fun π => f π + g π) = orderMean f + orderMean g := by
  rw [orderMean, orderMean, orderMean, sum_add_distrib, add_div]

theorem orderMean_sub (f g : (Fin G.card ≃ ↥G) → ℝ) :
    orderMean (fun π => f π - g π) = orderMean f - orderMean g := by
  rw [orderMean, orderMean, orderMean, sum_sub_distrib, sub_div]

theorem orderMean_scale (f : (Fin G.card ≃ ↥G) → ℝ) (c : ℝ) :
    orderMean (fun π => c * f π) = c * orderMean f := by
  rw [orderMean, orderMean, ← mul_sum, mul_div_assoc]

theorem orderMean_sum {A : Type} (S : Finset A) (f : (Fin G.card ≃ ↥G) → A → ℝ) :
    orderMean (fun π => ∑ a ∈ S, f π a) = ∑ a ∈ S, orderMean (fun π => f π a) := by
  simp only [orderMean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem orderMean_congr {f g : (Fin G.card ≃ ↥G) → ℝ} (h : ∀ π, f π = g π) :
    orderMean f = orderMean g := congrArg _ (funext h)

theorem orderMean_equiv (σ : Equiv.Perm ↥G) {f g : (Fin G.card ≃ ↥G) → ℝ}
    (h : ∀ π, f π = g (π.trans σ)) : orderMean f = orderMean g := by
  have e := Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl (Fin G.card)) σ) f g h
  rw [orderMean, orderMean, e]

theorem live_permute (π : Fin G.card ≃ ↥G) (σ : Equiv.Perm ↥G) (t : ℕ) (i : ↥G) :
    live (π.trans σ) t (σ i).val = live π t i.val := by
  simp [live, residual_mem]

theorem live_image (π : Fin G.card ≃ ↥G) (σ : Equiv.Perm ↥G) (t : ℕ)
    {i j : ↥G} (h : σ i = j) : live (π.trans σ) t j.val = live π t i.val := by
  rw [← h, live_permute]

theorem live_sum (π : Fin G.card ≃ ↥G) (ht : t ≤ G.card) :
    (∑ e ∈ G, live π t e) = t := by
  have he : G.filter (· ∈ residualSet π t) = residualSet π t := by
    ext e
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => residual_subset _ _ h)
  unfold live
  rw [sum_boole, he, residual_card π ht]

private theorem sum_on_fiber (S : Finset E) (e : E) (he : e ∈ S)
    (f : (Fin G.card ≃ ↥G) → E → ℝ) (r : (Fin G.card ≃ ↥G) → ℝ)
    (hp : ∀ i ∈ S, orderMean (fun π => f π e) = orderMean (fun π => f π i))
    (hr : ∀ π, (∑ i ∈ S, f π i) = r π) :
    orderMean (fun π => f π e) = orderMean r / S.card := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e,he⟩)
  rw [eq_div_iff hn.ne', mul_comm, ← funext hr, orderMean_sum]
  have h := sum_congr (s₁ := S) rfl hp
  rwa [sum_const,nsmul_eq_mul] at h

theorem liveSingle (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e : E) (he : e ∈ G) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e) = (t:ℝ) / G.card := by
  rw [sum_on_fiber G e he (fun π : Fin G.card ≃ ↥G => live π t) (fun _ => t)
    _ (fun π => live_sum π ht), orderMean_const]
  intro i hi
  apply orderMean_equiv (Equiv.swap (⟨e,he⟩ : ↥G) ⟨i,hi⟩)
  intro π
  exact (live_image π _ t (Equiv.swap_apply_left (⟨e,he⟩ : ↥G) ⟨i,hi⟩)).symm

theorem live_idem (π : Fin G.card ≃ ↥G) (t : ℕ) (e : E) :
    live π t e * live π t e = live π t e := by
  unfold live
  split <;> norm_num

/-- Sampling without replacement for specified live sites. -/
theorem livePair {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e f : E) (he : e ∈ G) (hf : f ∈ G) (hne : e ≠ f) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e * live π t f) =
      (t:ℝ) * ((t:ℝ)-1) / ((G.card:ℝ)*(G.card-1:ℝ)) := by
  have hf' := mem_erase.mpr ⟨hne.symm,hf⟩
  have hm : 0 < G.card := card_pos.mpr ⟨e,he⟩
  have hsum (π : Fin G.card ≃ ↥G) :
      (∑ i ∈ G.erase e, live π t e * live π t i) = ((t:ℝ)-1) * live π t e := by
    rw [← mul_sum]
    have h := sum_erase_add G (live π t) he
    rw [live_sum π ht] at h
    rw [eq_sub_of_add_eq h, mul_sub, live_idem]
    ring
  rw [sum_on_fiber (G.erase e) f hf'
    (fun π : Fin G.card ≃ ↥G => fun i => live π t e * live π t i)
    (fun π => ((t:ℝ)-1)*live π t e) _ hsum, orderMean_scale, liveSingle G t ht e he,
    card_erase_of_mem he, Nat.cast_sub hm, Nat.cast_one]
  · rw [div_mul_eq_div_div, ← mul_div_assoc, mul_comm ((t:ℝ)-1)]
  · intro i hi
    obtain ⟨hie,hi⟩ := mem_erase.mp hi
    let σ := Equiv.swap (⟨f,hf⟩ : ↥G) ⟨i,hi⟩
    have hfix : σ ⟨e,he⟩ = ⟨e,he⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hne (congrArg Subtype.val h))
        (fun h => hie.symm (congrArg Subtype.val h))
    apply orderMean_equiv σ
    intro π
    exact congrArg₂ (· * ·) (live_image π _ t hfix).symm
      (live_image π _ t (Equiv.swap_apply_left (⟨f,hf⟩ : ↥G) ⟨i,hi⟩)).symm

/-- Sampling without replacement for two live sites and one inserted site. -/
theorem liveTriple {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e f g : E) (he : e ∈ G) (hf : f ∈ G) (hg : g ∈ G) (hne : e ≠ f)
    (heg : e ≠ g) (hfg : f ≠ g) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e * live π t f * (1-live π t g)) =
      (t:ℝ) * ((t:ℝ)-1) * (G.card-t:ℝ) /
        ((G.card:ℝ)*(G.card-1:ℝ)*(G.card-2:ℝ)) := by
  have hf' := mem_erase.mpr ⟨hne.symm,hf⟩
  have hg' := mem_erase.mpr ⟨hfg.symm,mem_erase.mpr ⟨heg.symm,hg⟩⟩
  have hm : 0 < G.card := card_pos.mpr ⟨e,he⟩
  have hm' : 0 < (G.erase e).card := card_pos.mpr ⟨f,hf'⟩
  have hsum (π : Fin G.card ≃ ↥G) :
      (∑ i ∈ (G.erase e).erase f, live π t e * live π t f * (1-live π t i)) =
      ((G.card:ℝ)-t)*(live π t e * live π t f) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      card_erase_of_mem hf', Nat.cast_sub hm', card_erase_of_mem he, Nat.cast_sub hm, Nat.cast_one]
    have h₁ := sum_erase_add G (live π t) he
    have h₂ := sum_erase_add (G.erase e) (live π t) hf'
    rw [live_sum π ht] at h₁
    rw [eq_sub_of_add_eq h₂, eq_sub_of_add_eq h₁]
    have hx := congrArg (fun x => x * live π t f) (live_idem π t e)
    have hy := congrArg (fun x => x * live π t e) (live_idem π t f)
    linarith
  rw [sum_on_fiber ((G.erase e).erase f) g hg'
    (fun π : Fin G.card ≃ ↥G => fun i => live π t e * live π t f * (1-live π t i))
    _ _ hsum, orderMean_scale, livePair G t ht e f he hf hne,
    card_erase_of_mem hf', Nat.cast_sub hm', card_erase_of_mem he, Nat.cast_sub hm, Nat.cast_one]
  · rw [show (G.card:ℝ)-1-1 = G.card-2 by ring]
    simp only [div_mul_eq_div_div]
    ring
  · intro i hi
    obtain ⟨hif,hi⟩ := mem_erase.mp hi
    obtain ⟨hie,hi⟩ := mem_erase.mp hi
    let σ := Equiv.swap (⟨g,hg⟩ : ↥G) ⟨i,hi⟩
    have hfixe : σ ⟨e,he⟩ = ⟨e,he⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h => heg (congrArg Subtype.val h))
        (fun h => hie.symm (congrArg Subtype.val h))
    have hfixf : σ ⟨f,hf⟩ = ⟨f,hf⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hfg (congrArg Subtype.val h))
        (fun h => hif.symm (congrArg Subtype.val h))
    apply orderMean_equiv σ
    intro π
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (live_image π _ t hfixe).symm (live_image π _ t hfixf).symm)
      (congrArg (1 - ·) (live_image π _ t
        (Equiv.swap_apply_left (⟨g,hg⟩ : ↥G) ⟨i,hi⟩)).symm)

end EdgeOrders
