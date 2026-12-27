module

public import TreeCounts.Circulation

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts

variable {W : Type*} [Fintype W] {F B : W → W → ℝ}

def OrderedOn (F B : W → W → ℝ) (S : Finset W) (r : W → ℕ) : Prop :=
  (∀ i ∈ S, r i < S.card) ∧
  (∀ i ∈ S, ∀ j ∈ S, r i = r j → i = j) ∧
  (∀ i ∈ S, ∀ j ∈ S, B i j < F i j → r i < r j)

omit [Fintype W] in
lemma sink_order (hs : ∀ S : Finset W, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, F i j ≤ B i j)
    (S : Finset W) : ∃ r, OrderedOn F B S r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨v,hv,h⟩ := hs S hn
      obtain ⟨r,hr,hi,hb⟩ := ih (S.erase v) (erase_ssubset hv)
      let r' (i : W) := if i = v then (S.erase v).card else r i
      have he : (S.erase v).card < S.card := card_lt_card (erase_ssubset hv)
      have hh (i) (hi : i ∈ S) (hne : i ≠ v) : r i < (S.erase v).card :=
        hr i (mem_erase.mpr ⟨hne,hi⟩)
      refine ⟨r',?_,?_,?_⟩
      · intro i h'
        by_cases he' : i = v <;> simp [r',he',he]
        exact (hh i h' he').trans he
      · intro i h' j hj
        by_cases hv' : i = v <;> by_cases hv'' : j = v
        · exact fun _ => hv'.trans hv''.symm
        · intro heq
          simp [r',hv',hv''] at heq
          exact ((hh j hj hv'').ne heq.symm).elim
        · intro heq
          simp [r',hv',hv''] at heq
          exact ((hh i h' hv').ne heq).elim
        simp only [r',ite_eq_right hv',ite_eq_right hv'']
        exact hi i (mem_erase.mpr ⟨hv',h'⟩) j (mem_erase.mpr ⟨hv'',hj⟩)
      intro i h' j hj he'
      have hm : i ≠ v := by
        intro heq
        subst i
        exact he'.not_ge (h j hj)
      by_cases hq : j = v
      · simpa [r',hm,hq] using hh i h' hm
      simpa only [r',ite_eq_right hm,ite_eq_right hq] using
        hb i (mem_erase.mpr ⟨hm,h'⟩) j (mem_erase.mpr ⟨hq,hj⟩) he'
    have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
    exact ⟨fun _ => 0,by simp [OrderedOn,he]⟩

lemma arc_bound {s t f b k : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : s ≤ k)
    (hn : 0 ≤ f) (hb : 0 ≤ b) (h : b < f → s < t) :
    |s-t| * f ≤ 2*k*b - f*(s-t) := by
  rcases le_total s t with h'|h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    nlinarith [mul_nonneg (hs.trans hk) hb]
  rw [abs_of_nonneg (sub_nonneg.mpr h')]
  have hm : f ≤ b := le_of_not_gt fun hf => (h hf).not_ge h'
  nlinarith [mul_le_mul (show s-t ≤ k by linarith) hm hn (hs.trans hk)]

lemma budget (h : Conserved F) (hn : ∀ i j, 0 ≤ F i j) (hb : ∀ i j, 0 ≤ B i j)
    {r : W → ℕ} (ho : OrderedOn F B univ r) :
    (∑ i, ∑ j, |(r i:ℝ)-r j| * F i j) ≤
      2 * (Fintype.card W : ℝ) * ∑ i, ∑ j, B i j := by
  have hm (i : W) : (r i:ℝ) ≤ Fintype.card W := by
    simpa using (show (r i:ℝ) ≤ (univ : Finset W).card by
      exact_mod_cast (ho.1 i (mem_univ _)).le)
  have h1 (i j : W) : B i j < F i j → (r i:ℝ) < r j :=
    fun hh => by exact_mod_cast ho.2.2 i (mem_univ _) j (mem_univ _) hh
  have hx := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    arc_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hm i) (hn i j) (hb i j) (h1 i j)
  simpa only [sum_sub_distrib,← mul_sum,potential h (fun i => ↑(r i)),sub_zero] using hx

end TreeCounts
