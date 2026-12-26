module

public import FactorObstructions.Join

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

noncomputable def mark (M : Finset E) (e : E) : ℝ := if e ∈ M then 1 else 0

noncomputable def pos (x : E → ℝ) : Finset E := univ.filter fun e => 0 < x e

lemma mem_pos : e ∈ pos x ↔ 0 < x e := by simp [pos]

omit [Fintype V] in
lemma Matching.mark_degree (m : G.Matching x M) (v : V) :
    ∑ a ∈ G.star v, mark M a = 1 := by
  simp only [mark,sum_ite_mem,inter_comm (G.star v),sum_const,m.degree,one_nsmul]

omit [Fintype V] in
lemma mark_weight (M : Finset E) (w : E → ℝ) : weight w (mark M) = ∑ a ∈ M, w a := by
  simp [weight, mark, mul_ite,sum_ite_mem]

omit [Fintype V] in
lemma Matching.imperfect (m : G.Matching x M) (h : G.Fractional x)
    (hl : ∑ e ∈ M, w e < weight w x) : ∃ e ∈ M, x e < 1 := by
  by_contra! hn
  have hle (e : E) : mark M e ≤ x e := by
    unfold mark
    split
    · exact hn e (by assumption)
    exact h.nonneg _
  have eq : mark M = x := by
    funext e
    have hh := sum_eq_sum_iff_of_le (s := G.star (G.left e)) fun a _ => hle a
    exact hh.mp ((m.mark_degree _).trans (h.degree _).symm) e (mem_star.mpr (.inl rfl))
  rw [← eq, mark_weight] at hl
  exact (lt_irrefl _ hl)

omit [Fintype V] in
lemma Matching.large_cut (m : G.Matching x M)
    (h : 1 < ∑ e ∈ G.cut S, mark M e) : 1 < S.card := by
  by_contra! hn
  rcases Nat.eq_zero_or_pos S.card with he|he
  · rw [card_eq_zero.mp he] at h
    have hc : G.cut ∅ = ∅ := by ext; simp [mem_cut, crosses]
    simp [hc] at h
    linarith
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have hs : G.cut {v} ⊆ G.star v := by
    intro e he
    simp only [mem_cut,crosses,mem_singleton] at he
    exact mem_star.mpr (by unfold hits; tauto)
  have ht := sum_le_sum_of_subset_of_nonneg (f := mark M) hs
    (fun a _ _ => by unfold mark; split <;> simp)
  rw [m.mark_degree] at ht
  exact not_lt.mpr ht h

structure Active (G : Graph V E) (S : Finset V) : Prop where
  odd : Odd S.card
  left : 1 < S.card
  right : 1 < Sᶜ.card

def Tight (G : Graph V E) (x : E → ℝ) :=
  ∃ S, G.Active S ∧ ∑ e ∈ G.cut S, x e = 1

noncomputable def stepSet (G : Graph V E) (M : Finset E) (x : E → ℝ) : Finset ℝ :=
  M.image x ∪
  ((univ : Finset V).powerset.filter fun S => Odd S.card ∧
    1 < ∑ e ∈ G.cut S, mark M e).image fun S =>
      ((∑ e ∈ G.cut S, x e) - 1) / ((∑ e ∈ G.cut S, mark M e) - 1)

lemma mem_stepSet {r : ℝ} : r ∈ G.stepSet M x ↔ (∃ e ∈ M, x e = r) ∨
    (∃ S, (Odd S.card ∧ 1 < ∑ e ∈ G.cut S, mark M e) ∧
      ((∑ e ∈ G.cut S, x e) - 1) / ((∑ e ∈ G.cut S, mark M e) - 1) = r) := by
  simp [stepSet]

lemma Matching.active (m : G.Matching x M) (ho : Odd S.card)
    (hl : 1 < ∑ e ∈ G.cut S, mark M e) : G.Active S :=
  ⟨ho,m.large_cut hl,m.large_cut (by rw [complement]; exact hl)⟩

lemma Matching.positive_steps (m : G.Matching x M) (h : G.Fractional x)
    (ht : ¬G.Tight x) {r : ℝ} (hr : r ∈ G.stepSet M x) : 0 < r := by
  rcases mem_stepSet.mp hr with ⟨e,he,rfl⟩|⟨S,⟨ho,hl⟩,rfl⟩
  · exact m.positive e he
  have hgt := lt_of_le_of_ne (h.oddCut S ho)
    (fun he => ht ⟨S,m.active ho hl,he.symm⟩)
  exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr hl)

structure Step (G : Graph V E) (M : Finset E) (x : E → ℝ) (r : ℝ) : Prop where
  positive : 0 < r
  small : r < 1
  min : ∀ t ∈ G.stepSet M x, r ≤ t
  critical : r ∈ G.stepSet M x

lemma Matching.step (m : G.Matching x M) (h : G.Fractional x) (ht : ¬G.Tight x)
    (hl : ∑ e ∈ M, w e < weight w x) : ∃ r, G.Step M x r := by
  obtain ⟨e,he,hh⟩ := m.imperfect h hl
  have hm : x e ∈ G.stepSet M x := mem_stepSet.mpr (.inl ⟨e,he,rfl⟩)
  obtain ⟨r,hr,hu⟩ := exists_min_image _ (fun t : ℝ => t) ⟨_,hm⟩
  exact ⟨r,m.positive_steps h ht hr,(hu _ hm).trans_lt hh,hu,hr⟩

end FactorObstructions.Graph
