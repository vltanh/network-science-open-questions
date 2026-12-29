module

public import EdgeOrders.Terminal
public import EdgeOrders.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] [Fintype V]

/-- The targets share one inserted graph and a common remaining degree vector. -/
private theorem mass_from_state (k : ℕ) (T : Finset (Finset (V × V)))
    (F : Finset (V × V)) (j : V → ℕ)
    (h : ∀ G ∈ T, simple G ∧ F ⊆ G ∧ (G \ F).card = k ∧ degree (G \ F) = j) :
    (∑ G ∈ T, finish G (G \ F)) ≤ 1 := by
  induction k generalizing T F j with
  | zero =>
    rcases T.eq_empty_or_nonempty with ht|⟨G,hG⟩
    · simp [ht]
    have h0 : ∀ R ∈ T, R = F := by
      intro R hR
      obtain ⟨_,hs,hc,_⟩ := h R hR
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hc)) hs
    have he : T = {F} := by
      ext R
      rw [mem_singleton]
      exact ⟨h0 R, fun h' => by rwa [h', ← h0 G hG]⟩
    simp [he, finish, orderSum_empty]
  | succ k ih =>
    let w (e : V × V) := (j e.1 : ℝ) * (j e.2 : ℝ)
    let D := ∑ e ∈ eligible F, w e
    have hw : ∀ e, 0 ≤ w e := fun _ => by unfold w; positivity
    have hD : 0 ≤ D := sum_nonneg (fun e _ => hw e)
    have row (G : Finset (V × V)) (hG : G ∈ T) :
        finish G (G \ F) = ∑ e ∈ eligible F,
          (if e ∈ G then w e / D * finish G (G \ insert e F) else 0) := by
      obtain ⟨hg,hs,hc,hj⟩ := h G hG
      have hset : (eligible F).filter (fun e => e ∈ G) = G \ F := by
        ext i
        simp only [mem_filter, eligible_mem, mem_sdiff]
        exact ⟨fun H => ⟨H.2, H.1.2⟩, fun H => ⟨⟨hg i H.1,H.2⟩,H.1⟩⟩
      have hway (e : V × V) : ways (G \ F) e = w e := by
        unfold ways w
        rw [hj]
      have hd : available G (G \ F) = D := by
        have hs' : G \ (G \ F) = F := by
          ext e
          simp only [mem_sdiff]
          exact ⟨fun H => by by_contra hf; exact H.2 ⟨H.1,hf⟩,
            fun hf => ⟨hs hf, fun e => e.2 hf⟩⟩
        unfold available
        rw [hs']
        exact sum_congr rfl fun e _ => hway e
      rw [finish_step G (card_pos.mp (hc ▸ Nat.succ_pos k)), ← sum_filter, hset]
      exact sum_congr rfl fun e _ => by rw [hway,hd, sdiff_insert]
    simp_rw [sum_congr (s₁ := T) rfl row]
    rw [sum_comm]
    calc
      _ ≤ ∑ e ∈ eligible F, w e / D := by
        refine sum_le_sum fun e he => ?_
        let j' (v : V) := j v - (if e.1 = v ∨ e.2 = v then 1 else 0)
        rw [← sum_filter, ← mul_sum]
        refine mul_le_of_le_one_right (div_nonneg (hw e) hD)
          (ih _ (insert e F) j' ?_)
        intro G hG
        obtain ⟨hT,hi⟩ := mem_filter.mp hG
        obtain ⟨hg,hs,hc,hj⟩ := h G hT
        have hei := mem_sdiff.mpr ⟨hi, ((eligible_mem _ _).mp he).2⟩
        refine ⟨hg, insert_subset hi hs, ?_, ?_⟩
        · rw [sdiff_insert, card_erase_of_mem hei, hc, Nat.add_sub_cancel]
        rw [sdiff_insert]
        funext v
        have hv := degree_erase hei v
        rw [hj] at hv
        exact Nat.eq_sub_of_add_eq hv
      _ ≤ 1 := by
        simp only [div_eq_mul_inv, ← sum_mul]
        change D * D⁻¹ ≤ 1
        rcases hD.eq_or_lt with hd|hd
        · simp [← hd]
        exact (mul_inv_cancel₀ hd.ne').le

/-- Success probability bound for any family of simple regular targets. -/
theorem successfulMass (T : Finset (Finset (V × V))) (d : ℕ)
    (h : ∀ G ∈ T, simple G ∧ regular G d) :
    (∑ G ∈ T, finish G G) ≤ 1 := by
  simpa using mass_from_state (Fintype.card V * d / 2) T ∅ (fun _ => d) (by
    intro G hG
    obtain ⟨hg,hd⟩ := h G hG
    unfold regular at hd
    have he := degree_sum hg
    simp [hd] at he
    refine ⟨hg, empty_subset _, ?_, ?_⟩
    · simp [he]
    · simp only [sdiff_empty]
      exact funext hd)

/-- Eventwise bound for the actual restart law on a finite target family. -/
theorem samplerRestart (T : Finset (Finset (V × V))) (d : ℕ) (c : ℝ)
    (ht : T.Nonempty) (hc : 0 < c) (h : ∀ G ∈ T, simple G ∧ regular G d)
    (hl : ∀ G ∈ T, c ≤ (T.card : ℝ) * finish G G)
    (B : Finset (Finset (V × V))) (hb : B ⊆ T) :
    c ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤ 1 - c := by
  let p (G : Finset (V × V)) := if G ∈ T then finish G G else 0
  let u (G : Finset (V × V)) := if G ∈ T then (T.card : ℝ)⁻¹ else 0
  have hn : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
  have hp : mass p univ = ∑ G ∈ T, finish G G := by
    simp [mass, p]
  have hu : mass u univ = 1 := by
    simp only [mass, u, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hu' : ∀ G, 0 ≤ u G := by
    intro G
    unfold u
    split <;> positivity
  have hbound : ∀ G, c * u G ≤ p G := by
    intro G
    by_cases hG : G ∈ T
    · simp only [p, u, ite_eq_left hG, ← div_eq_mul_inv]
      rw [div_le_iff₀ hn, mul_comm]
      exact hl G hG
    simp [u, p, hG]
  have hb₁ : mass p B = ∑ G ∈ B, finish G G :=
    sum_congr rfl fun G hG => ite_eq_left (hb hG)
  have hb₂ : mass u B = (B.card : ℝ) / (T.card : ℝ) := by
    calc
      _ = ∑ _ ∈ B, (T.card : ℝ)⁻¹ := sum_congr rfl fun G hG => ite_eq_left (hb hG)
      _ = _ := by simp [div_eq_mul_inv]
  rw [← hp, ← hb₁, ← hb₂]
  exact ⟨success _ _ _ hu hbound, restart _ _ _ hc hu
    (hp.trans_le (successfulMass T d h)) hu' hbound B⟩

end EdgeOrders
