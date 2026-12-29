module

public import EdgeOrders.Sampler

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G S F : Finset (V × V)} {P : Type} [DecidableEq P]

private theorem missed {e : V × V} (he : e ∈ F)
    (hg : e ∉ G) (t : ℕ) (U : V → Finset P) : draw G t F U = 0 := by
  induction t generalizing F U with
  | zero =>
    have h : F ≠ G := fun h => hg (h ▸ he)
    simp [draw,h]
  | succ t ih =>
    rw [draw]
    exact sum_eq_zero fun a _ => by rw [ih (mem_insert_of_mem he),zero_div]

omit [DecidableEq P] in
theorem choices_count (U : V → Finset P) (hu : ∀ v, (U v).card = degree S v) :
    ((choices (G \ S) U).card:ℝ) = available G S := by
  simp only [choices,available,card_sigma,card_product,hu,Nat.cast_sum,Nat.cast_mul,ways]

omit [Fintype V] in
private theorem consume_count {e : V × V} (he : e ∈ S)
    {U : V → Finset P} (hu : ∀ v, (U v).card = degree S v)
    {a : P × P} (ha : a ∈ U e.1 ×ˢ U e.2) (v : V) :
    (consume U ⟨e,a⟩ v).card = degree (S.erase e) v := by
  have h := degree_erase he v
  by_cases h₁ : e.1 = v
  · subst v
    simp [consume,card_erase_of_mem (mem_product.mp ha).1,hu,←h]
  by_cases h₂ : e.2 = v
  · subst v
    simp [consume,h₁,card_erase_of_mem (mem_product.mp ha).2,hu,←h]
  simp [consume,h₁,h₂,hu,←h]

/-- At any compatible state, the uniform point process has the edge-order completion law. -/
theorem targetDraw {P : Type} [DecidableEq P] (G S : Finset (V × V))
    (hg : simple G) (hs : S ⊆ G) (U : V → Finset P)
    (hu : ∀ v, (U v).card = degree S v) :
    draw G S.card (G \ S) U = finish G S := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|hn
    · have hx (v : V) : U v = ∅ := card_eq_zero.mp ((hu v).trans (by simp [degree,incident]))
      simp [draw,hx,finish,orderSum_empty]
    have hc : S.card = (S.card-1)+1 := by have := card_pos.mpr hn; omega
    rw [hc,draw,choices_count U hu,choices,sum_sigma,finish_step G hn]
    symm
    apply Eq.trans _ (sum_subset (eligible_subset hg hs) ?_)
    · apply sum_congr rfl
      intro e he
      have h (a : P × P) (ha : a ∈ U e.1 ×ˢ U e.2) :
          draw G (S.card-1) (insert e (G \ S)) (consume U ⟨e,a⟩) =
            finish G (S.erase e) := by
        rw [←sdiff_erase (hs he),←card_erase_of_mem he]
        exact ih _ (erase_ssubset he) ((erase_subset _ _).trans hs) _ (consume_count he hu ha)
      rw [sum_congr rfl (fun a ha => congrArg (fun x => x/available G S) (h a ha)),
        sum_const,nsmul_eq_mul,card_product,hu,hu,ways,Nat.cast_mul]
      ring
    intro e he hn'
    have h : e ∉ G := fun hg' => ((eligible_mem _ _).mp he).2 (mem_sdiff.mpr ⟨hg',hn'⟩)
    exact sum_eq_zero fun a _ => by
      rw [missed (mem_insert_self e _) h,zero_div]

/-- The initial state with d unused points at each vertex has the regular target law. -/
theorem oneRun (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    draw G (Fintype.card V * d / 2) ∅ (fun _ => (univ : Finset (Fin d))) = finish G G := by
  have ht := degree_sum hg
  unfold regular at hr
  simp only [hr,sum_const,card_univ,smul_eq_mul] at ht
  simpa [ht,Nat.mul_div_cancel_left] using
    targetDraw G G hg (Subset.refl _) (fun _ => (univ : Finset (Fin d))) (by simp [hr])

/-- A uniform pointwise minorant controls both success and all events after restarts. -/
theorem restartBound {W : Type} [Fintype W] (p q : W → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ ∧ ∀ B : Finset W, |mass p B / mass p univ - mass q B| ≤ 1-c := by
  exact ⟨success _ _ _ hq h,restart _ _ _ hc hq hp hn h⟩

/-- Independent failures followed by a successful outcome give the conditional law. -/
theorem retryLaw (a s : ℝ) (hs : 0 < s) (hu : s ≤ 1) :
    HasSum (fun k : ℕ => (1-s)^k * a) (a/s) := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hu)
    (sub_lt_self (1:ℝ) hs)).mul_right a
  simpa only [sub_sub_cancel,div_eq_inv_mul] using h

end EdgeOrders
