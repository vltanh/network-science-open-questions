module

public import PositiveDiameter.Projection
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option

@[expose] public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*}

/-- The new point is a true twin of x. -/
def clone (G : V → V → Prop) (x : V) : Option V → Option V → Prop
  | none, none => False
  | none, some v => x = v ∨ G x v
  | some u, none => u = x ∨ G u x
  | some u, some v => G u v

variable [Fintype V]

/-- Total degree with a formal loop counted twice. -/
noncomputable def closedDegree (G : V → V → Prop) (x : V) : ℕ :=
  (∑ y, if x = y ∨ G x y then 1 else 0) +
  (∑ y, if y = x ∨ G y x then 1 else 0)

noncomputable def without (G : V → V → Prop) (x : V) : ℕ :=
  (((univ.erase x) ×ˢ (univ.erase x)).filter fun p => G p.1 p.2).card

variable {G : V → V → Prop} {n : ℕ} {P : Profile V n} {x : V}

lemma level_degree (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card) :
    closedDegree G x + (n - 2) = 2 * Fintype.card V := by
  have hl : (P.holes G).card + 2 ≤ (block G x).card := by omega
  obtain ⟨hi, hc, hcl⟩ := large_block hn hf hl
  have hs := many_extras hn hf hl
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((block G x) ∩ P.extras).card by omega)
  obtain ⟨hm, he⟩ := mem_inter.mp hv
  have hh := P.extra_jumps he
  have ht := (P.internal hi).2.2
  rw [(P.internal (P.extra_inside he)).2.2, ((hcl _).mp hm).1] at hh
  have hv₁ : ∑ y ∈ P.extras, jump (P.level x) (P.target y) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hk := localized hn hf hx hy
    rw [(P.internal (P.extra_inside hy)).2.2]
    exact ite_eq_right (not_lt.mpr hk.2)
  have hv₂ : ∑ y ∈ P.extras, jump (P.level y) (P.level x) = 0 :=
    sum_eq_zero fun _ hy => ite_eq_right (not_lt.mpr (localized hn hf hx hy).1)
  have h₁ : ∀ y, (if x = y ∨ G x y then 1 else 0) + jump (P.level x) (P.target y) = 1 := by
    intro y
    by_cases h : x = y
    · subst y; simp [jump, ht]
    by_cases hj : P.target y ≤ P.level x + 1
    · simp [hc.1 y ⟨h, hj⟩, jump, not_lt.mpr hj]
    · have ha : ¬ G x y := fun e => hj (hf _ _ e).2
      simp [h, ha, jump, lt_of_not_ge hj]
  have h₂ : ∀ y, (if y = x ∨ G y x then 1 else 0) + jump (P.level y) (P.level x) = 1 := by
    intro y
    by_cases h : y = x
    · subst y; simp [jump]
    by_cases hj : P.level x ≤ P.level y + 1
    · simp [hc.2 y ⟨h, ht.le.trans hj⟩, jump, not_lt.mpr hj]
    · have ha : ¬ G y x := fun e => hj (ht.ge.trans (hf _ _ e).2)
      simp [h, ha, jump, lt_of_not_ge hj]
  have h₃ := sum_congr (s₁ := (univ : Finset V)) rfl fun y _ => h₁ y
  have h₄ := sum_congr (s₁ := (univ : Finset V)) rfl fun y _ => h₂ y
  rw [sum_add_distrib, ← card_eq_sum_ones, card_univ, ← sum_add_sum_compl P.spine
    (fun y => jump (P.level x) (P.target y))] at h₃
  rw [sum_add_distrib, ← card_eq_sum_ones, card_univ, ← sum_add_sum_compl P.spine
    (fun y => jump (P.level y) (P.level x))] at h₄
  unfold Profile.extras at hv₁ hv₂
  unfold closedDegree
  omega

lemma size_sum (G : V → V → Prop) :
    size G = ∑ x, ∑ y, if G x y then 1 else 0 := by
  unfold size
  rw [show (univ : Finset (V × V)) = univ ×ˢ univ by ext; simp, count_filter]

theorem clone_size (G : V → V → Prop) (x : V) :
    size (clone G x) = size G + closedDegree G x := by
  rw [size_sum, size_sum]
  have ht : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) →
      (if p then 1 else 0) = (if q then 1 else 0) := by
    intro p q _ _ h
    by_cases hp : p
    · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]
  have h₁ : ∀ y, (if clone G x none (some y) then 1 else 0) =
      (if x = y ∨ G x y then 1 else 0) := fun _ => ht Iff.rfl
  have h₂ : ∀ y, (if clone G x (some y) none then 1 else 0) =
      (if y = x ∨ G y x then 1 else 0) := fun _ => ht Iff.rfl
  have h₃ : ∀ y z, (if clone G x (some y) (some z) then 1 else 0) =
      (if G y z then 1 else 0) := fun _ _ => ht Iff.rfl
  have h₄ : ¬ clone G x none none := id
  simp only [univ_option, sum_insertNone, h₁, h₂, h₃, ite_eq_right h₄, zero_add,
    sum_add_distrib, closedDegree]
  omega

lemma omit_sum (G : V → V → Prop) (x : V) :
    (∑ y, if x = y ∨ G x y then 1 else 0) =
      (∑ y ∈ univ.erase x, if G x y then 1 else 0) + 1 := by
  rw [← sum_erase_add _ _ (mem_univ x)]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun y hy => ?_
    simp [Ne.symm (mem_erase.mp hy).1]
  · simp

theorem without_size (hl : Loopless G) (x : V) :
    without G x + closedDegree G x = size G + 2 := by
  have hh := omit_sum (fun u v => G v u) x
  have h₂ : (∑ y, if y = x ∨ G y x then 1 else 0) =
      (∑ y ∈ univ.erase x, if G y x then 1 else 0) + 1 := by
    simpa only [eq_comm] using hh
  unfold closedDegree without
  rw [omit_sum, h₂, size_sum, count_filter]
  dsimp only
  have he := sum_erase_add (univ : Finset V) (fun y => if G x y then 1 else 0) (mem_univ x)
  rw [ite_eq_right (hl x), add_zero] at he
  rw [← sum_erase_add (univ : Finset V) (fun u => ∑ v, if G u v then 1 else 0)
    (mem_univ x), ← he]
  have hu : ∀ u, (∑ v, if G u v then 1 else 0) =
      (∑ v ∈ univ.erase x, if G u v then 1 else 0) + (if G u x then 1 else 0) :=
    fun u => (sum_erase_add _ _ (mem_univ x)).symm
  simp_rw [hu]
  rw [sum_add_distrib]
  omega

end PositiveDiameter
