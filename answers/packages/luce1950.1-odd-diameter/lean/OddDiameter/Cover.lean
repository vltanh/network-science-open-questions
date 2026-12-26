module

public import OddDiameter.Packing

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {H : Finset V} {x y z : V} {n k T t : ℕ}

noncomputable def low (G : V → Finset V) (T : ℕ) (x : V) :=
  if (G x).card ≤ T then G x else ∅

lemma Walk.split (hw : Walk G x y n) (T : ℕ) :
    Walk (low G T) x y n ∨
      ∃ z i j, T < (G z).card ∧ i+j = n ∧ Walk G x z i ∧ Walk G z y j := by
  induction hw with
  | stop => exact .inl (.stop _)
  | @step a b c s e w ih =>
    by_cases ha : (G a).card ≤ T
    · rcases ih with ih|⟨z, i, j, hz, ht, hx, hy⟩
      · exact .inl (.step (by simp [low, ha, e]) ih)
      · exact .inr ⟨z, i+1, j, hz, by omega, .step e hx, hy⟩
    · exact .inr ⟨a, 0, s+1, by omega, by omega, .stop _, .step e w⟩

variable [Fintype V]

noncomputable def high (G : V → Finset V) (T : ℕ) :=
  univ.filter fun v => T < (G v).card

lemma high_budget (G : V → Finset V) (T : ℕ) :
    T * (high G T).card ≤ excess G := by
  apply le_trans _ (show (∑ v ∈ high G T, load G v) ≤ excess G from
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  rw [Nat.mul_comm, ← sum_const_nat (s := high G T) (m := T) (f := fun _ => T) (fun _ _ => rfl)]
  apply sum_le_sum
  intro v hv
  have := (mem_filter.mp hv).2
  unfold load
  omega

theorem cover (h : Budget G (2*k+1)) (T : ℕ) :
    Fintype.card V ≤ (ball (rev G) (high G T) k).card ∨
    Fintype.card V ≤ (ball G (high G T) k).card + moore T (2*k+1) := by
  by_cases he : ∀ x, x ∈ ball (rev G) (high G T) k
  · exact .inl (by rw [← card_univ]; exact card_le_card fun x _ => he x)
  push Not at he
  obtain ⟨x, hx⟩ := he
  have ht : univ ⊆ ball G (high G T) k ∪ ball (low G T) {x} (2*k+1) := by
    intro y _
    obtain ⟨s, hs, hw⟩ := h.close x y
    rcases hw.split T with hm|⟨z, i, j, hz, ht, ha, hb⟩
    · exact mem_union.mpr (.inr (mem_ball.mpr ⟨x, mem_singleton_self _, s, hs, hm⟩))
    · have hm : z ∈ high G T := mem_filter.mpr ⟨mem_univ _, hz⟩
      have hu : k < i := by
        by_contra! hh
        exact hx (mem_ball.mpr ⟨z, hm, i, hh, ha.reverse⟩)
      exact mem_union.mpr (.inl (mem_ball.mpr ⟨z, hm, j, by omega, hb⟩))
  have hl : ∀ v, (low G T v).card ≤ T := by
    intro v
    unfold low
    split <;> simp_all only [card_empty, Nat.zero_le]
  have hs := Nat.add_le_add_left (bounded_ball hl x (2*k+1)) (ball G (high G T) k).card
  right
  rw [← card_univ]
  exact (card_le_card ht).trans ((card_union_le _ _).trans hs)

theorem packing_bound (hk : 2 ≤ k) (h : Budget G (2*k+1)) (T : ℕ) :
    ∃ S, (Packing G k S ∨ Packing (rev G) k S) ∧
      2*Fintype.card V + excess G ≤
        2*k*excess G + (2*k+1)*(high G T).card + 2*moore T (2*k+1) + S.card := by
  rcases cover h T with ht|ht
  · refine ⟨_, .inr (tip_packing h.enlarge.reverse (high G T) k), ?_⟩
    have hb := ball_bound hk h.enlarge.reverse (high G T)
    rw [rev_excess h.enlarge] at hb
    omega
  · refine ⟨_, .inl (tip_packing h.enlarge (high G T) k), ?_⟩
    have hb := ball_bound hk h.enlarge (high G T)
    omega

theorem stability (hk : 2 ≤ k) (h : Budget G (2*k+1)) (T : ℕ) :
    ∃ S, (Packing G k S ∨ Packing (rev G) k S) ∧ k * S.card ≤ Fintype.card V ∧
      T * (2*Fintype.card V + excess G) ≤
        T * (2*k*excess G + 2*moore T (2*k+1) + S.card) + (2*k+1)*excess G := by
  obtain ⟨S, hp, hb⟩ := packing_bound hk h T
  refine ⟨S, hp, ?_, ?_⟩
  · rcases hp with hp|hp
    · exact packing_size h.enlarge hp
    · exact packing_size h.enlarge.reverse hp
  · have h₁ := Nat.mul_le_mul_left T hb
    have h₂ := Nat.mul_le_mul_left (2*k+1) (high_budget G T)
    nlinarith

theorem split_bound (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hs : ¬ HasRun G k) (hr : ¬ HasRun (rev G) k) (T : ℕ) :
    2*Fintype.card V + excess G ≤
      2*k*excess G + (2*k+1)*(high G T).card + 2*moore T (2*k+1) := by
  obtain ⟨S, hp, hb⟩ := packing_bound hk h T
  have he : S.card = 0 := hp.elim (fun p => p.empty hk hs) (fun p => p.empty hk hr)
  omega

theorem no_run_gap (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hs : ¬ HasRun G k) (hr : ¬ HasRun (rev G) k) :
    2*(2*k+2)*Fintype.card V + excess G ≤
      2*(2*k+2)*(k*excess G + moore (2*k+2) (2*k+1)) := by
  have ht := Nat.mul_le_mul_left (2*k+2) (split_bound hk h hs hr (2*k+2))
  have hu := Nat.mul_le_mul_left (2*k+1) (high_budget G (2*k+2))
  nlinarith

theorem large_no_run (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V)
    (ha : ¬ (HasRun G k ∨ HasRun (rev G) k)) :
    Fintype.card V ≤ k * excess G := by
  have hc := no_run_gap hk h (not_or.mp ha).1 (not_or.mp ha).2
  by_contra! hf
  have h₁ := Nat.mul_le_mul_left k hc
  have h₂ := Nat.mul_lt_mul_of_pos_left (show k * excess G < Fintype.card V by omega)
    (show 0 < 2*k*(2*k+2)-1 from Nat.sub_pos_of_lt (by nlinarith))
  rw [Nat.sub_mul, Nat.sub_mul] at h₂
  have h₃ : 1 ≤ 2*k*(2*k+2) := by nlinarith
  have h₄ := Nat.mul_le_mul_right (k * excess G) h₃
  rw [Nat.lt_sub_iff_add_lt] at h₂
  have h₆ := Nat.sub_add_cancel h₄
  nlinarith

theorem eventual (hk : 2 ≤ k) (h : Budget G (2*k+1))
    (hm : 2*k+1 < Fintype.card V)
    (hb : 2*k*(2*k+2)*moore (2*k+2) (2*k+1) ≤ Fintype.card V) :
    Fintype.card V ≤ k * excess G + k+2 := by
  by_cases ha : HasRun G k ∨ HasRun (rev G) k
  · exact either_run hk h hm ha
  have ht := large_no_run hk h hb ha
  omega

end OddDiameter
