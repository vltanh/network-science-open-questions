module

public import LateClique.HistoryLabels
public import LateClique.HistoryLimit
public import LateClique.RegularDisconnection

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {d k n m : ℕ} {E : EdgeSet k} {S : Finset (Fin (m+k))}

def markedCount (d k : ℕ) (f : EdgeHistory (Fin n) → ℝ) :=
  historyMean d fun G w => successNumber d k G * f w

def markedJoint (d : ℕ) (f : EdgeHistory (Fin n) → ℝ) :=
  historyMean d fun G w => indicator (fun H => regular d H ∧ disconnected H) G * f w

lemma marked_sum {α : Type} (d : ℕ) (E : EdgeSet k) (s : Finset α)
    (g : α → Schedule k → EdgeHistory (Fin m) → ℝ) (c : ℝ) :
    markedMean d E (fun σ w => (∑ a ∈ s, g a σ w) / c) =
      (∑ a ∈ s, markedMean d E (g a)) / c := by
  simp only [markedMean,historyMean,← mul_div_assoc,mul_sum,history_div]
  rw [history_sum _ _ _ s (fun a G w =>
    indicator (realizes d E) G * g a (readHistory w).1 (readHistory w).2)]

lemma markedCount_sum (d k : ℕ) (f : EdgeHistory (Fin n) → ℝ) :
    markedCount d k f =
      ∑ S ∈ powersetCard k univ, historyMean d
        (fun G w => indicator (smallFinish d S) G * f w) := by
  have h (G : Graph (Fin n)) : successNumber d k G =
      ∑ S ∈ powersetCard k univ, indicator (smallFinish d S) G := by
    simp [counted,successNumber,successes,indicator,sum_boole]
  simp only [markedCount,historyMean,h,sum_mul]
  rw [history_sum _ _ _ (powersetCard k univ) (fun S G w =>
    indicator (smallFinish d S) G * f w)]

lemma site_average (d m : ℕ) (f : EdgeHistory (Fin (m+(d+1))) → ℝ) :
    markedMean d (fullSet (d+1)) (uniformSites (d+1) m f) =
      markedCount d (d+1) f / (m+(d+1)).choose (d+1) := by
  let g (S : Finset (Fin (m+(d+1)))) := siteTest (d+1) m S f
  change markedMean d (fullSet (d+1)) (fun σ w =>
    (∑ S ∈ powersetCard (d+1) univ, g S σ w) / (m+(d+1)).choose (d+1)) = _
  rw [marked_sum d (fullSet (d+1)) (powersetCard (d+1) univ) g,markedCount_sum]
  congr 1
  exact sum_congr rfl (fun S hS => site_marked (mem_powersetCard.mp hS).2 f)

def cliqueCount (n d : ℕ) := finalMean (V:=Fin n) d (successNumber d (d+1))

lemma site_count (d m : ℕ) :
    cliqueCount (m+(d+1)) d =
      ((m+(d+1)).choose (d+1):ℝ) *
        process (V:=Fin (d+1) ⊕ Fin m) d (realizes d (fullSet (d+1))) := by
  rw [cliqueCount,mean_successes,Nat.add_sub_cancel,realizes_clique]

lemma count_ratio (d m : ℕ) (f : EdgeHistory (Fin (m+(d+1))) → ℝ) :
    markedMean d (fullSet (d+1)) (uniformSites (d+1) m f) /
      process (V:=Fin (d+1) ⊕ Fin m) d (realizes d (fullSet (d+1))) =
      markedCount d (d+1) f / cliqueCount (m+(d+1)) d := by
  rw [site_average,div_div,site_count]

def shapeMass (n d : ℕ) :=
  process (V:=Fin n) d (fun G => regular d G ∧ leadingShape d (d+1) G)

lemma shape_count (d : ℕ) (G : Graph (Fin n)) :
    indicator (fun H => regular d H ∧ leadingShape d (d+1) H) G ≤ successNumber d (d+1) G := by
  unfold indicator
  split
  · rename_i h
    obtain ⟨S,hs,hg,_⟩ := ((leading_iff _ _ _).mp h.2).2
    have h1 : 1 ≤ #(successes d (d+1) G) := card_pos.mpr ⟨S,successes_mem.mpr ⟨hs,hg⟩⟩
    unfold successNumber
    exact_mod_cast h1
  exact Nat.cast_nonneg _

lemma overlap_bound {a b c x : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hx : 0 ≤ x ∧ x ≤ 1) :
    a*x + c ≤ b*x + a := by
  have h := mul_le_mul_of_nonneg_right hb hx.1
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx.2)]

lemma count_compare (d : ℕ) {f : EdgeHistory (Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    markedCount d (d+1) f + shapeMass n d ≤ markedJoint d f + cliqueCount n d ∧
    markedJoint d f + shapeMass n d ≤ markedCount d (d+1) f + joint n d := by
  have ha (G : Graph (Fin n)) (z) := overlap_bound (shape_count d G) (shape_le (d+1) d (regular d) G) (hf z)
  have hb (G : Graph (Fin n)) (z) := overlap_bound (shape_le (d+1) d (regular d) G) (shape_count d G) (hf z)
  let t := d * Fintype.card (Fin n) / 2
  have h1 := history_mono d t emptyGraph ha
  have h2 := history_mono d t emptyGraph hb
  rw [history_plus,history_plus,history_graph,history_graph] at h1 h2
  exact ⟨h1,h2⟩

lemma markedCount_bounds (d k : ℕ) {f : EdgeHistory (Fin n) → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    0 ≤ markedCount d k f ∧ markedCount d k f ≤ finalMean (V:=Fin n) d (successNumber d k) := by
  have hp (G : Graph (Fin n)) : 0 ≤ successNumber d k G := Nat.cast_nonneg _
  refine ⟨history_nonneg d _ _ (fun G z => mul_nonneg (hp G) (hf z).1),?_⟩
  unfold markedCount historyMean finalMean
  rw [← history_graph]
  exact history_mono _ _ _ (fun G z => mul_le_of_le_one_right (hp G) (hf z).2)

end LateClique
