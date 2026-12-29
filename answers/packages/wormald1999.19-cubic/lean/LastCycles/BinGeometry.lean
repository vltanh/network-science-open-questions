module

public import LastCycles.Envelope
public import LateClique.TimeScale

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

abbrev Bins (l y : ℕ) := Fin l → Fin (y+1)

variable {d n m l r I y S M g : ℕ} {z : Bins l y}

def peak (z : Bins l y) := univ.sup (fun u => (z u).val)

def high (z : Bins l y) (u : Fin l) := max (z u).val (z ((finRotate l).symm u)).val

def lengthUp (z : Bins l y) (u : Fin l) := high z u - (z u).val

def binVariation (z : Bins l y) := ∑ u, lengthUp z u

lemma peak_le (z : Bins l y) : peak z ≤ y := Finset.sup_le fun u _ => Nat.le_of_lt_succ (z u).isLt

lemma le_peak (z : Bins l y) (u : Fin l) : (z u).val ≤ peak z :=
  le_sup (f:=fun i => (z i).val) (mem_univ u)

lemma le_high (z : Bins l y) (u : Fin l) : (z u).val ≤ high z u := le_max_left _ _

lemma high_le (z : Bins l y) (u : Fin l) : high z u ≤ peak z :=
  max_le (le_peak _ _) (le_peak _ _)

lemma drop_exists (z : Bins l y) (u : Fin l) {s : ℕ} (hs : (z u).val ≤ s) (hp : s < peak z) :
    ∃ w, (z w).val ≤ s ∧ s < high z w := by
  by_contra! h
  obtain ⟨v,_,hv⟩ := exists_mem_eq_sup (univ : Finset (Fin l)) ⟨u,mem_univ _⟩
    (fun v => (z v).val)
  have hv' : s < (z v).val := by rw [← hv]; exact hp
  have h' (w : Fin l) (hw : s < (z w).val) : s < (z (finRotate l w)).val := by
    apply lt_of_not_ge
    intro he
    have h₀ := h _ he
    rw [high,Equiv.symm_apply_apply] at h₀
    exact hw.not_ge ((le_max_right _ _).trans h₀)
  exact (cycle_induction (fun w => s < (z w).val) v hv' h' u).not_ge hs

lemma peak_variation (z : Bins l y) (u : Fin l) :
    peak z ≤ (z u).val + binVariation z := by
  let sets (w : Fin l) := Ico (z w).val (high z w)
  have h : Ico (z u).val (peak z) ⊆ univ.biUnion sets := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
    obtain ⟨w,hw⟩ := drop_exists z u h₁ h₂
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_Ico.mpr hw⟩
  have hb := (card_le_card h).trans card_biUnion_le
  simp only [sets,Nat.card_Ico] at hb
  unfold binVariation lengthUp
  omega

lemma bin_multiplicity (A : Finset (Bins l y)) (h : ∀ z ∈ A, peak z = M ∧ binVariation z = g) :
    #A ≤ (g+1)^l := by
  let D (z : ↥A) (u : Fin l) : Fin (g+1) :=
    ⟨M - (z.val u).val,by
      obtain ⟨hm,hg⟩ := h z z.property
      have := peak_variation z.val u
      omega⟩
  have hi : Function.Injective D := by
    intro a b he
    apply Subtype.ext
    ext u
    have he' := congrArg Fin.val (congrFun he u)
    unfold D at he'
    have ha := (le_peak a.val u).trans (h a a.property).1.le
    have hb := (le_peak b.val u).trans (h b b.property).1.le
    simp only at he'
    omega
  simpa using Fintype.card_le_of_injective D hi

end LastCycles
