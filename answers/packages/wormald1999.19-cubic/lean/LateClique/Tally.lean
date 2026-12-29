module

public import LateClique.Shuffle

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

def tally (χ : Pattern L) (t : ℕ) (c : Bool) :=
  #((earlier L t).filter fun p => χ p = c)

@[simp] lemma tally_zero (χ : Pattern L) (c) : tally χ 0 c = 0 := by simp [tally]

lemma tally_succ (χ : Pattern L) (hp : position p = t) (c : Bool) :
    tally χ (t+1) c = tally χ t c + if χ p = c then 1 else 0 := by
  unfold tally
  rw [earlier_succ hp,filter_insert]
  by_cases h : χ p = c
  · simp [h,card_insert_of_notMem,hp]
  simp [h]

lemma tally_total (χ : Pattern L) (h : t ≤ 2*L) :
    tally χ t false + tally χ t true = t := by
  simpa only [tally,Bool.not_eq_false,earlier_card h] using
    card_filter_add_card_filter_not (s:=earlier L t) (fun p => χ p = false)

lemma tally_mono (χ : Pattern L) (c) (h : i ≤ j) : tally χ i c ≤ tally χ j c :=
  card_le_card (filter_subset_filter _ (earlier_mono _ h))

lemma tally_change (χ : Pattern L) (h : i ≤ j) (hj : j ≤ 2*L) (c) :
    tally χ j c + i ≤ tally χ i c + j := by
  have h₁ := tally_mono χ (!c) h
  have h₂ := tally_total χ hj
  have h₃ := tally_total χ (h.trans hj)
  cases c <;> simp at h₁ <;> omega

def flipColors (χ : Pattern L) : Pattern L := fun p => !χ p

@[simp] lemma flip_tally (χ : Pattern L) (t : ℕ) (c : Bool) :
    tally (flipColors χ) t c = tally χ t (!c) := by cases c <;> simp [tally,flipColors]

def consistent (χ : Pattern L) (ω : Drawing n L) (t : ℕ) : Prop :=
  ∀ p q, position p < t → position q < t → ω p = ω q → χ p = χ q

@[simp] lemma consistent_zero (χ : Pattern L) (ω : Drawing n L) : consistent χ ω 0 := by
  simp [consistent]

@[simp] lemma flip_consistent (χ : Pattern L) (ω : Drawing n L) (t : ℕ) :
    consistent (flipColors χ) ω t ↔ consistent χ ω t := by
  simp [flipColors,consistent]

lemma consistent.mono (h : consistent χ ω t) (hi : i ≤ t) : consistent χ ω i :=
  fun p q hp hq => h p q (hp.trans_le hi) (hq.trans_le hi)

lemma consistent.update_pre (h : consistent χ (Function.update ω p x) (t+1))
    (hp : position p = t) : consistent χ ω t := by
  intro u v hu hv he
  have hh := update_agree ω p x
  rw [hp] at hh
  exact h u v (by omega) (by omega) (by rw [hh _ hu,hh _ hv,he])

end LateClique
