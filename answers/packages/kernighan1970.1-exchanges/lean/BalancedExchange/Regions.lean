module

public import BalancedExchange.Surplus

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

def Region (L : Finset (Finset V)) (C : Finset V) : Prop :=
  C ∈ L ∨ ∃ u, C = {u}

omit [DecidableEq V] [Fintype V] in
theorem Region.compare (lam : Hierarchy L) (s : Region L S) (t : Region L T) :
    S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  rw [disjoint_left]
  rcases s with h | ⟨u, rfl⟩
  · rcases t with g | ⟨v, rfl⟩
    · simpa only [disjoint_left] using lam S h T g
    · grind
  · grind

omit [Fintype V] in
theorem Region.pick (L : Finset (Finset V)) (P : Finset V → Prop) (ok : P {u}) :
    ∃ C, Region L C ∧ u ∈ C ∧ P C ∧ ∀ S ∈ L, C ⊆ S → P S → S = C := by
  classical
  let M := (insert {u} L).filter fun S => u ∈ S ∧ P S
  obtain ⟨C, hc, large⟩ := M.exists_max_image card
    ⟨{u}, mem_filter.mpr ⟨mem_insert_self _ _, mem_singleton_self _, ok⟩⟩
  obtain ⟨mem, hu, good⟩ := mem_filter.mp hc
  refine ⟨C, ?_, hu, good, fun S hs cs ps => ?_⟩
  · rcases mem_insert.mp mem with rfl | h
    · exact Or.inr ⟨u, rfl⟩
    · exact Or.inl h
  · exact (eq_of_subset_of_card_le cs
      (large S (mem_filter.mpr ⟨mem_insert_of_mem hs, cs hu, ps⟩))).symm

theorem single_even (p : V → Option B) (u : V) : Equitable p {u} := by
  intro i j
  simp only [count_sum, sum_singleton, tick]
  split_ifs <;> decide

theorem Region.even (h : Region L C) (good : Good L p T) (sub : C ⊆ T) : Equitable p C := by
  rcases h with mem | ⟨u, rfl⟩
  · exact good C mem sub
  · exact single_even _ _

def SplitsAt (L : Finset (Finset V)) (C T : Finset V) : Prop :=
  ∀ S ∈ L, S ⊂ T → S ⊆ C ∨ S ⊆ T \ C

omit [Fintype V] in
theorem child (lam : Hierarchy L) (ut : u ∈ T) (ne : T ≠ {u}) :
    ∃ C, Region L C ∧ u ∈ C ∧ C ⊂ T ∧ SplitsAt L C T := by
  obtain ⟨C, reg, uc, sub, large⟩ := Region.pick L (fun S => S ⊂ T)
    (show ({u} : Finset V) ⊂ T by grind)
  refine ⟨C, reg, uc, sub, fun S hs st => ?_⟩
  rcases Region.compare lam (S := S) (Or.inl hs) reg with sc | cs | dis
  · exact Or.inl sc
  · exact Or.inl (by rw [large S hs cs st])
  · rw [disjoint_left] at dis
    exact Or.inr (by grind)

theorem Good.complete (parts : SplitsAt L C T) (left : Good L q C)
    (right : Good L r (T \ C)) (full : Equitable (glue C q r) T) :
    Good L (glue C q r) T := by
  intro S hs st
  rcases eq_or_ssubset_of_subset st with rfl | ss
  · exact full
  rcases parts S hs ss with sc | sd
  · exact equitable_congr (fun x hx => by simp [glue, sc hx]) (left S hs sc)
  · exact equitable_congr (fun x hx => by simp [glue, (mem_sdiff.mp (sd hx)).2]) (right S hs sd)

theorem Good.extend (parts : SplitsAt L C T) (left : Good L q C)
    (good : Good L p T) (loc : LocalTo p q C) (full : Equitable q T) : Good L q T := by
  intro S hs st
  rcases eq_or_ssubset_of_subset st with rfl | ss
  · exact full
  rcases parts S hs ss with sc | sd
  · exact left S hs sc
  · exact equitable_congr (fun x hx => (loc x (mem_sdiff.mp (sd hx)).2).symm) (good S hs st)

omit [DecidableEq B] [Fintype V] in
theorem glue_local (sub : C ⊆ T) (h : LocalTo p r (T \ C)) :
    LocalTo p (glue C q r) T := by
  intro x hx
  simp [glue, show x ∉ C by grind, h x (by grind)]

omit [DecidableEq B] [Fintype V] in
theorem Same.combine (s : Same p q u) (t : Quiet p r) :
    Same p (glue C q r) u := by
  intro x ne
  by_cases h : x ∈ C <;> simp [glue, h, s x ne, t x]

theorem shift_sum (sub : C ⊆ T) (left : LocalTo p q C) (right : LocalTo p r (T \ C))
    (i : B) : tally (glue C q r) T i - tally p T i =
    tally q C i - tally p C i + (tally r (T \ C) i - tally p (T \ C) i) := by
  unfold tally
  rw [glue_counts left (fun x hx => right x (by grind)), left.enlarge sub,
    right.enlarge sdiff_subset]

end BalancedExchange
