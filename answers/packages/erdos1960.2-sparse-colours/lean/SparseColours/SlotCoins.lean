module

public import SparseColours.SlotOrder

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Shift

open SparseColours.Occ

variable {t b : ℕ} {S : Finset (Fin t)}

/-- A slot with coin value false is moved to the front. -/
def front (σ : Fin t → Bool) : Finset (Fin t) := univ.filter fun i => ¬ σ i = true

@[simp] lemma mem_front {σ : Fin t → Bool} {i : Fin t} :
    i ∈ front σ ↔ ¬ σ i = true := by simp [front]

lemma coin_count (σ : Fin t → Bool) : (front σ).card + heads σ = t := by
  rw [front,heads,Nat.add_comm,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

/-- Resample exactly the slots indexed by the bijection e. -/
def refresh (e : Fin b ≃ ↥S) (σ : Fin t → Bool) (τ : Fin b → Bool) (i : Fin t) : Bool :=
  if hi : i ∈ S then τ (e.symm ⟨i,hi⟩) else σ i

private def exchange (e : Fin b ≃ ↥S) (p : (Fin t → Bool) × (Fin b → Bool)) :=
  (refresh e p.1 p.2, fun j => p.1 (e j))

private lemma exchange_twice (e : Fin b ≃ ↥S) : Function.Involutive (exchange e) := by
  rintro ⟨σ,τ⟩
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S <;> simp [exchange,refresh,hi]
  · funext j
    simp [exchange,refresh]

lemma avg_pair {U W : Type} [Fintype U] [Fintype W] (f : U × W → ℝ) :
    avg f = avg (fun u => avg fun w => f (u,w)) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← Finset.mul_sum,
    mul_inv_rev]
  ring

lemma avg_refresh (e : Fin b ≃ ↥S) (f : (Fin t → Bool) → ℝ) :
    avg f = avg (fun σ => avg fun τ => f (refresh e σ τ)) := by
  let π := (⟨exchange e,exchange e,exchange_twice e,exchange_twice e⟩ :
    Equiv.Perm ((Fin t → Bool) × (Fin b → Bool)))
  have h := avg_equiv (fun p => f p.1) π
  rw [avg_pair,avg_pair] at h
  simp only [avg_const] at h
  exact h

lemma front_outside (e : Fin b ≃ ↥S) (σ : Fin t → Bool) (τ : Fin b → Bool) :
    front (refresh e σ τ) \ S = front σ \ S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi,refresh]

lemma front_inside (e : Fin b ≃ ↥S) (σ : Fin t → Bool) (τ : Fin b → Bool) :
    (front (refresh e σ τ) ∩ S).card = (front τ).card := by
  symm
  apply card_bij (fun i _ => (e i).val)
  · intro i hi
    refine mem_inter.mpr ⟨?_,(e i).property⟩
    simpa [refresh,(e i).property] using hi
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    obtain ⟨hf,hs⟩ := mem_inter.mp hi
    refine ⟨e.symm ⟨i,hs⟩,?_,by simp⟩
    simpa [refresh,hs] using hf

lemma skip_count (e : Fin b ≃ ↥S) (σ : Fin t → Bool) (τ : Fin b → Bool) (m : ℕ)
    (hm : t ≤ m) :
    m - (front (refresh e σ τ)).card = m-t + heads τ + (t - b - (front σ \ S).card) := by
  have h := card_sdiff_add_card_inter (front (refresh e σ τ)) S
  rw [front_outside,front_inside] at h
  have hs : b = S.card := by rw [← Fintype.card_fin b,Fintype.card_congr e,Fintype.card_coe]
  have hu := card_le_card (show front σ \ S ⊆ Sᶜ from fun _ h =>
    mem_compl.mpr (Finset.mem_sdiff.mp h).2)
  rw [card_compl,Fintype.card_fin] at hu
  have hb := (card_le_univ S).trans_eq (Fintype.card_fin t)
  have hc := coin_count τ
  omega

end SparseColours.Shift
