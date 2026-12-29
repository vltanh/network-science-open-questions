module

public import LateClique.Reinsert
public import LateClique.Counts
public import LateClique.SmallCut

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {d k n m : ℕ} {E : EdgeSet k} {S : Finset (Fin (m+k))}

lemma pull_history {V W : Type} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : Graph W) (d t : ℕ) (P : Graph V → Prop) (Q : Graph W → Prop)
    (h : ∀ J, P (pull e J) ↔ Q J) (f : EdgeHistory W → ℝ) :
    history d t (pull e G) (fun H z => indicator P H * f (z.map fun a => a.image e)) =
      history d t G (fun H z => indicator Q H * f z) := by
  induction t generalizing G f with
  | zero => simp [history,indicator,h]
  | succ t ih =>
    rw [history,history,← pull_options e G d,card_map,sum_map]
    simp only [map_nonempty]
    split
    · congr 1
      apply sum_congr rfl
      rintro ⟨x,y⟩ _
      rw [← pull_link]
      simp only [List.map_cons,image_insert,image_singleton]
      convert! ih (link G (e x) (e y)) (fun z => f ({e x,e y} :: z)) using 1
    exact ih G f

lemma label_membership (hs : #S = k) (x : Fin k ⊕ Fin m) :
    x ∈ leftSide k m ↔ cliqueLabels k m S hs x ∈ S := by
  cases x with
  | inl a =>
    exact iff_of_true (inl_leftSide _ _) (by
      let e : Fin k ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
      exact (e a).property)
  | inr b =>
    let e : Fin m ≃ {v : Fin (m+k) // v ∉ S} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe,hs,Fintype.card_fin]
        omega)
    exact iff_of_false (inr_leftSide _ _) (e b).property

lemma history_small (d m : ℕ) (f : EdgeHistory (Fin (d+1) ⊕ Fin m) → ℝ) :
    historyMean d (fun H z => indicator (realizes d (fullSet (d+1))) H * f z) =
      historyMean d (fun H z => indicator (smallFinish d (leftSide (d+1) m)) H * f z) := by
  have h (H) (hs : stopped d H) (w) :
      indicator (realizes d (fullSet (d+1))) H * f w =
        indicator (smallFinish d (leftSide (d+1) m)) H * f w := by
    simp [indicator,left_regular d m H hs.1.simple]
  exact le_antisymm (history_final_mono (fun H hs w => (h H hs w).le))
    (history_final_mono (fun H hs w => (h H hs w).ge))

def siteTest (k m : ℕ) (S : Finset (Fin (m+k))) (f : EdgeHistory (Fin (m+k)) → ℝ)
    (σ : Schedule k) (w : EdgeHistory (Fin m)) :=
  if h : #S = k then f ((insertSchedule σ w).map fun a => a.image (cliqueLabels k m S h))
  else 0

lemma site_marked {S : Finset (Fin (m+(d+1)))} (hs : #S = d+1)
    (f : EdgeHistory (Fin (m+(d+1))) → ℝ) :
    markedMean d (fullSet (d+1)) (siteTest (d+1) m S f) =
      historyMean d (fun H z => indicator (smallFinish d S) H * f z) := by
  let e := cliqueLabels (d+1) m S hs
  let g (w : EdgeHistory (Fin (d+1) ⊕ Fin m)) := f (w.map (fun a => a.image e))
  have h : siteTest (d+1) m S f = fun σ w => g (insertSchedule σ w) := by
    funext σ w
    rw [siteTest,dite_eq_left hs]
  rw [h,marked_reinsert,history_small,historyMean,historyMean,Fintype.card_congr e]
  unfold g
  convert! pull_history e emptyGraph d (d * Fintype.card (Fin (m+(d+1))) / 2) _ _
    (pull_small e (label_membership hs) d) f using 1
  congr!

lemma uniform_range (k m : ℕ) {f : EdgeHistory (Fin (m+k)) → ℝ}
    (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (σ : Schedule k) (w : EdgeHistory (Fin m)) :
    0 ≤ uniformSites k m f σ w ∧ uniformSites k m f σ w ≤ 1 := by
  have h (S : Finset (Fin (m+k))) : 0 ≤ siteTest k m S f σ w ∧ siteTest k m S f σ w ≤ 1 := by
    unfold siteTest
    split
    · exact hf _
    simp
  have hc : 0 < ((m+k).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨div_nonneg (sum_nonneg (fun S _ => (h S).1)) hc.le,?_⟩
  rw [uniformSites,div_le_one hc]
  have ha := sum_le_sum (s:=(univ : Finset (Fin (m+k))).powersetCard k)
    (fun S _ => (h S).2)
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ,
    Fintype.card_fin,siteTest] using ha

end LateClique
