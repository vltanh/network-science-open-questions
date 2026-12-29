module

public import LateClique.TimingDefs
public import LateClique.HistoryShape

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {d k n m : ℕ} {E : EdgeSet k} {S : Finset (Fin (m+k))}

variable {j : ℕ} {G : Graph (Fin (m+(d+1)))} {z : EdgeHistory (Fin (m+(d+1)))}

def rankHit (j : ℕ) (σ : Schedule k) : ℝ := if firstRank σ ≤ j then 1 else 0

def timely (d m j : ℕ) (S : Finset (Fin (m+(d+1)))) (G : Graph (Fin (m+(d+1))))
    (w : EdgeHistory (Fin (m+(d+1)))) : Prop :=
  ∃ h : #S = d+1, smallFinish d S G ∧ siteRank (d+1) m S h w ≤ j

def timedSites (d m j : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) :=
  (powersetCard (d+1) univ).filter (fun S => timely d m j S G w)

lemma timed_mem {S : Finset (Fin (m+(d+1)))} :
    S ∈ timedSites d m j G z ↔ timely d m j S G z := by
  unfold timedSites
  rw [mem_filter]
  exact and_iff_right_of_imp (fun h => mem_powersetCard.mpr ⟨subset_univ _,h.choose⟩)

lemma timed_exists : (timedSites d m j G z).Nonempty ↔ lateClique d m j G z := by
  simp only [Finset.Nonempty,timed_mem,timely,lateClique]

lemma timed_subset : timedSites d m j G z ⊆ successes d (d+1) G := by
  intro S hS
  obtain ⟨h,hs,_⟩ := timed_mem.mp hS
  exact successes_mem.mpr ⟨h,hs⟩

lemma unlabel_rank (hs : #S = k) (w : EdgeHistory (Fin k ⊕ Fin m)) :
    siteRank k m S hs (w.map fun a => a.image (cliqueLabels k m S hs)) =
      firstRank (readHistory w).1 := by
  rw [siteRank,List.map_map]
  simp [Function.comp_def,image_image]

lemma site_timing {S : Finset (Fin (m+(d+1)))} (hs : #S = d+1) (j : ℕ) :
    historyMean d (fun G z => if timely d m j S G z then 1 else 0) =
      markedMean (m:=m) d (fullSet (d+1)) (fun σ _ => rankHit j σ) := by
  let e := cliqueLabels (d+1) m S hs
  let f (w : EdgeHistory (Fin (m+(d+1)))) : ℝ := if siteRank (d+1) m S hs w ≤ j then 1 else 0
  have ha (H w) : (if timely d m j S H w then (1:ℝ) else 0) =
      indicator (smallFinish d S) H * f w := by
    by_cases h : smallFinish d S H
    · simp [timely,h,hs,indicator,f]
    simp [timely,h,indicator]
  have hb (w : EdgeHistory (Fin (d+1) ⊕ Fin m)) :
      rankHit j (readHistory w).1 = f (w.map fun a => a.image e) := by
    rw [rankHit,← unlabel_rank hs w]
  simp only [ha,markedMean,hb]
  rw [history_small,historyMean,historyMean,Fintype.card_congr e]
  symm
  convert! pull_history e emptyGraph d (d * Fintype.card (Fin (m+(d+1))) / 2) _ _
    (pull_small e (label_membership hs) d) f using 1
  congr!

def timedMass (d m j : ℕ) := historyMean d (fun G z => (#(timedSites d m j G z):ℝ))

lemma timed_mass (d m j : ℕ) :
    timedMass d m j = ((m+(d+1)).choose (d+1):ℝ) *
      markedMean (m:=m) d (fullSet (d+1)) (fun σ _ => rankHit j σ) := by
  let f (S : Finset (Fin (m+(d+1)))) G z : ℝ := if timely d m j S G z then 1 else 0
  have h (G z) : (#(timedSites d m j G z):ℝ) =
      ∑ S ∈ powersetCard (d+1) univ, f S G z := by simp [f,sum_boole,timedSites]
  simp only [timedMass,historyMean,h]
  rw [history_sum _ _ _ _ f]
  have hs (S : Finset (Fin (m+(d+1)))) (hS : S ∈ powersetCard (d+1) univ) :
      historyMean d (f S) = markedMean (m:=m) d (fullSet (d+1))
        (fun σ _ => rankHit j σ) :=
    site_timing (mem_powersetCard.mp hS).2 j
  unfold historyMean at hs
  rw [sum_congr rfl hs,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

end LateClique
