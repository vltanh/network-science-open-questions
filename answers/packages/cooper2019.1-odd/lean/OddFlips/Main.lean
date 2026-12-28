module

public import OddFlips.Records
public import OddFlips.Count

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OddFlips

/-- An edge outside a spanning tree for large degree, `lem:dense`. -/
theorem dense (d m b : ℤ) (hd : 100 ≤ d) (hm : d-18 ≤ m)
    (he : (d-19)*m ≤ 2*(b+m-1+20*d)) : 20 ≤ b := by
  nlinarith [mul_nonneg (show 0 ≤ d-100 by omega) (show 0 ≤ m-82 by omega)]

/-- Supply of edges in a large component for bounded degree, `lem:sparse`. -/
theorem sparse (d n m b : ℤ) (hd : 3 ≤ d) (hu : d < 100)
    (hn : 6000000 ≤ n) (hm : n ≤ 11*m)
    (he : d*m ≤ 2*(b+m-1+20*(d+1)*d)+20) :
    10*(2*d) ≤ b := by
  nlinarith [mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ m by omega),
    mul_nonneg (show 0 ≤ 99-d by omega) (show 0 ≤ d+1 by omega)]

/-- Greedy avoidance of conflicts, `lem:reserve`. -/
theorem reserve {I : Type} (s : Finset I) (r k : ℕ) (bad : I → Finset I)
    (hr : 0 < r) (hb : ∀ i, (bad i).card ≤ r)
    (hi : ∀ i, i ∈ bad i) (hs : ∀ i j, i ∈ bad j → j ∈ bad i)
    (hc : k*r ≤ s.card) :
    ∃ t : Finset I, t ⊆ s ∧ t.card = k ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ bad i := by
  induction k generalizing s with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hc
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    have hh : k*r ≤ (s \ bad x).card := by
      have h₁ := card_sdiff_add_card_inter s (bad x)
      have h₂ : (s ∩ bad x).card ≤ r := (card_le_card inter_subset_right).trans (hb x)
      omega
    obtain ⟨t,ht,hk,hp⟩ := ih _ hh
    have ho (i : I) (h : i ∈ t) : i ∉ bad x := (mem_sdiff.mp (ht h)).2
    have hn : x ∉ t := fun h => ho x h (hi x)
    refine ⟨insert x t, insert_subset hx (ht.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hk]
    · intro i hi' j hj' hne
      rcases mem_insert.mp hi' with rfl | ht₁ <;>
        rcases mem_insert.mp hj' with rfl | ht₂
      · exact (hne rfl).elim
      · exact ho _ ht₂
      · exact fun h => ho _ ht₁ (hs _ _ h)
      · exact hp _ ht₁ _ ht₂ hne

private theorem rightward {V : Type} (L R : V → Prop) (x : V) (s t u : List V)
    (hs : s ≠ []) (hu : u ≠ [] ∨ R x) :
    Moves L R (s ++ x :: (t ++ u)) (s ++ t ++ x :: u) := by
  induction t generalizing s with
  | nil => simp only [List.nil_append, List.append_nil]; exact .stay _
  | cons y t ih =>
    have hh : t ++ u ≠ [] ∨ R x := hu.imp_left (by simp_all)
    have h₀ := Moves.exchange (left := L) (right := R) s x y (t ++ u) (.inl hs) hh
    have h₁ := ih (s ++ [y]) (by simp)
    simp only [List.append_assoc, List.singleton_append] at h₁
    simpa only [List.cons_append, List.append_assoc] using h₀.join h₁

private theorem leftward {V : Type} (L R : V → Prop) (x : V) (s t u : List V)
    (hx : L x) (hu : u ≠ []) :
    Moves L R (s ++ t ++ x :: u) (s ++ x :: (t ++ u)) := by
  induction t generalizing s with
  | nil => simp only [List.nil_append, List.append_nil]; exact .stay _
  | cons y t ih =>
    have h₀ := ih (s ++ [y])
    simp only [List.append_assoc, List.singleton_append] at h₀
    have hh : t ++ u ≠ [] := by simp [hu]
    have h₁ := Moves.exchange (left := L) (right := R) s y x (t ++ u) (.inr hx) (.inl hh)
    simpa only [List.cons_append, List.append_assoc] using h₀.join h₁

private theorem inside {V : Type} (L R : V → Prop) (s t u : List V)
    (hs : s ≠ []) (hu : u ≠ []) :
    Moves L R (s ++ t ++ u) (s ++ t.reverse ++ u) := by
  induction t generalizing u with
  | nil => exact .stay _
  | cons x t ih =>
    have h₀ := rightward L R x s t u hs (.inl hu)
    have h₁ := ih (x :: u) (by simp)
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using h₀.join h₁

/-- Path reversal under endpoint permissions, `lem:reverse`. -/
theorem reversePath {V : Type} (L R : V → Prop) (b p c : V) (t : List V)
    (hp : L p) (hc : L c) (hb : R b) :
    Moves L R (b :: p :: (t ++ [c])) (c :: (t.reverse ++ [p,b])) := by
  have h₀ := Moves.exchange (left := L) (right := R) [] b p (t ++ [c])
    (.inr hp) (.inr hb)
  have h₁ := rightward L R b [p] (t ++ [c]) [] (by simp) (.inr hb)
  have h₂ := leftward L R c [] (p::t) [b] hc (by simp)
  have h₃ := inside L R [c] (p::t) [b] (by simp) (by simp)
  simp only [List.nil_append, List.append_nil, List.reverse_cons, List.append_assoc,
    List.cons_append] at h₀ h₁ h₂ h₃
  exact ((h₀.join h₁).join h₂).join h₃

/-- An exclusive neighbor outside the forbidden set, `lem:detour`. -/
theorem detour {V : Type} (A B F : Finset V) (h : A.card = B.card)
    (hs : ((B \ A) ∩ F).card < (A \ B).card) :
    ∃ z ∈ B, z ∉ A ∧ z ∉ F := by
  by_contra hno
  have hi : B \ A ⊆ (B \ A) ∩ F := by
    intro z hz
    apply mem_inter.mpr
    exact ⟨hz, by_contra fun h' =>
      hno ⟨z,(mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2,h'⟩⟩
  exact (not_lt_of_ge ((card_sdiff_comm h).le.trans (card_le_card hi))) hs

end OddFlips
