module

public import SparseColours.SlotCoins
public import SparseColours.ManyLeaves

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Shift

open SparseColours.Occ

variable {V A : Type} [Fintype V] {t L b : ℕ}

/-- The front contains the unmarked front slots. The initial offset counts
unmarked slots moved to the back. -/
def hidden (b : ℕ) (w : Fresh V (L+t)) (S : Finset (Fin t)) (σ : Fin t → Bool) (k : ℕ) :=
  selectedBag w.val (readSet L (front σ \ S) (k + (t - b - (front σ \ S).card)))

lemma hidden_mono (b : ℕ) (w : Fresh V (L+t)) (S : Finset (Fin t)) (σ : Fin t → Bool) :
    Monotone (hidden b w S σ) := by
  intro i j h
  exact selected_mono w.val (read_subset (by rfl) (Nat.add_le_add_right h _))

def observed (w : Fresh V (L+t)) (σ : Fin t → Bool) (F : Multiset (Pair V) → A) :=
  onBand t L F (prefixBag (move (arrange L (front σ)) w))

lemma coupled {F : Multiset (Pair V) → A} (hF : ignoresLeaves F)
    {w : Fresh V (L+t)} {S : Finset (Fin t)}
    (hs : S ⊆ eligible (Fin.natAddEmb L) w.val) (e : Fin b ≃ ↥S)
    (σ : Fin t → Bool) (τ : Fin b → Bool) :
    observed w (refresh e σ τ) F =
      onBand t L F (fun m => hidden b w S σ (m-t + heads τ)) := by
  funext m
  unfold observed onBand
  split
  · rename_i hm
    let U := front (refresh e σ τ)
    have hT : front σ \ S ⊆ U := by rw [← front_outside e σ τ]; exact sdiff_subset
    have hE : U \ (front σ \ S) ⊆ eligible (Fin.natAddEmb L) w.val := by
      rw [← front_outside e σ τ]
      change U \ (U \ S) ⊆ _
      rw [sdiff_sdiff_self_left]
      exact Subset.trans inter_subset_right hs
    rw [read_arranged _ _ hm.1 hm.2]
    have h := ignore_outer (L:=L) (t:=t) hF w.val hT hE (m-U.card)
    unfold U at h
    rw [h,skip_count e σ τ _ hm.1]
    rfl
  · rfl

lemma avg_observed (F : Multiset (Pair V) → A) (φ : (ℕ → A) → ℝ) (L t : ℕ) :
    avg (fun w : Fresh V (L+t) => φ (onBand t L F (prefixBag w))) =
      avg (fun w : Fresh V (L+t) => avg fun σ : Fin t → Bool => φ (observed w σ F)) := by
  conv_rhs => rw [avg_comm (fun (w : Fresh V (L+t)) (σ : Fin t → Bool) => φ (observed w σ F))]
  have he (σ : Fin t → Bool) : avg (fun w : Fresh V (L+t) => φ (observed w σ F)) =
      avg (fun w : Fresh V (L+t) => φ (onBand t L F (prefixBag w))) :=
    (avg_equiv (fun w : Fresh V (L+t) => φ (onBand t L F (prefixBag w)))
      (move (arrange L (front σ)))).symm
  simp_rw [he,avg_const]

lemma bounded_mean {U : Type} [Fintype U] [Nonempty U] {f : U → ℝ} (h : ∀ x, |f x| ≤ 1) :
    |avg f| ≤ 1 := (mean_abs f).trans ((avg_le h).trans_eq (avg_const _))

lemma one_word {F : Multiset (Pair V) → A} (hF : ignoresLeaves F)
    (φ : (ℕ → A) → ℝ) (hφ : ∀ p, |φ p| ≤ 1)
    (w : Fresh V (L+t)) (S : Finset (Fin t))
    (hs : b ≤ (eligible (Fin.natAddEmb L) w.val).card →
      S ⊆ eligible (Fin.natAddEmb L) w.val ∧ S.card = b) :
    |avg (fun σ : Fin t → Bool => φ (observed w σ F)) -
     avg (fun σ => fairMean b (fun j =>
       φ (onBand t L F (fun m => hidden b w S σ (m-t+j)))))| ≤
    2 * (if (eligible (Fin.natAddEmb L) w.val).card < b then (1:ℝ) else 0) := by
  split
  · apply (abs_sub _ _).trans
    rw [mul_one,show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (bounded_mean fun _ => hφ _)
      (bounded_mean fun _ => bounded_mean fun _ => hφ _)
  · rename_i h
    obtain ⟨he,hc⟩ := hs (not_lt.mp h)
    let e : Fin b ≃ ↥S :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hc)).symm
    rw [avg_refresh e]
    simp only [coupled hF he, fairMean,sub_self,abs_zero,mul_zero,le_refl]

lemma shift_from_leaves {n t L b : ℕ} {ε : ℝ}
    (h : 2 * avg (fun ω : Fresh (Fin n) (L+t) =>
      if (eligible (Fin.natAddEmb L) ω.val).card < b then (1:ℝ) else 0) ≤ ε) :
    PathShift n t L b ε := by
  have mark (w : Fresh (Fin n) (L+t)) : ∃ S : Finset (Fin t),
      b ≤ (eligible (Fin.natAddEmb L) w.val).card →
      S ⊆ eligible (Fin.natAddEmb L) w.val ∧ S.card = b := by
    by_cases he : b ≤ (eligible (Fin.natAddEmb L) w.val).card
    · obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr he
      exact ⟨S,fun _ => mem_powersetCard.mp hS⟩
    · exact ⟨∅,fun hh => (he hh).elim⟩
  choose S hS using mark
  refine ⟨fun w => hidden b w (S w),fun w => hidden_mono _ _ _,?_⟩
  intro A F hF φ hφ
  have hw := avg_le (fun w => one_word hF φ hφ w (S w) (hS w))
  rw [mul_avg] at hw
  have hu : avg (fun w : Fresh (Fin n) (L+t) => φ (onBand t L F (prefixBag w))) =
      avg (fun w : Fresh (Fin n) (L+t) => avg fun σ : Fin t → Bool => φ (observed w σ F)) := by
    convert! avg_observed F φ L t using 1 <;> congr!
  rw [hu,← avg_sub]
  exact (mean_abs _).trans (hw.trans h)

theorem binomial_shift : BinomialShift := by
  intro D Γ
  obtain ⟨c,hc,h⟩ := many_leaves D Γ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn t ht ht'
  obtain ⟨b,hb,hb',hE⟩ := hn t ht ht'
  exact ⟨b,hb,hb',shift_from_leaves hE⟩


end SparseColours.Shift
