module

public import OrbitCuts.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

private lemma oneChange {J A : Type} [Fintype J] (x : J → A)
    (i : J) (a : A) (h : a ≠ x i) :
    hd x (Function.update x i a) = 1 := by
  apply card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  by_cases e : j = i
  · simp [e, Ne.symm h]
  · simp [e, Function.update_of_ne]

private lemma nonzero {J A : Type} [Fintype J] (ha : rich A)
    (x y : J → A) (n : ℕ) (hp : 0 < hd x y) (hl : hd x y ≤ n) :
    Steps (fun u v => hd u v = 1) n x y := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact .cons (show hd x y = 1 by omega) (.nil _)
    obtain ⟨i, hi⟩ := card_pos.mp hp
    have hxy := (mem_filter.mp hi).2
    by_cases hm : hd x y ≤ n
    · obtain ⟨a,hx,hy⟩ := ha (x i) (y i)
      have hd' : hd (Function.update x i a) y = hd x y := by
        unfold hd
        congr 1
        ext j
        by_cases e : j = i
        · simp [e, hxy, hy]
        · simp [e, Function.update_of_ne]
      exact .cons (oneChange x i a hx) (ih _ (by omega) (by omega))
    · have hd' : hd (Function.update x i (y i)) y = hd x y - 1 := by
        unfold hd
        rw [← card_erase_of_mem hi]
        congr 1
        ext j
        by_cases e : j = i
        · simp [e]
        · simp [e, Function.update_of_ne]
      exact .cons (oneChange x i (y i) (Ne.symm hxy)) (ih _ (by omega) (by omega))

/-- Construct prescribed-length Hamming walks in `lem:hamming`. -/
theorem hamming {J A : Type} [Fintype J] [Nonempty J]
    (ha : rich A) (x y : J → A) (n : ℕ) (hn : 2 ≤ n) (hl : hd x y ≤ n) :
    Steps (fun u v => hd u v = 1) n x y := by
  by_cases h : x = y
  · subst y
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨a,hx,_⟩ := ha (x j) (x j)
    have hz : hd (Function.update x j a) x = 1 := by
      unfold hd
      simpa only [hd, ne_comm] using oneChange x j a hx
    cases n with
    | zero => omega
    | succ n =>
      exact .cons (oneChange x j a hx) (nonzero ha _ _ n (by omega) (by omega))
  · apply nonzero ha _ _ n _ hl
    by_contra! he
    apply h
    funext i
    by_contra hne
    have hp : 0 < hd x y := card_pos.mpr ⟨i, by simp [hne]⟩
    omega

private lemma combine {J A B C : Type} [Fintype J]
    (V : (J → B) × C → (J → B) × C → Prop)
    {x y : J → A} {w z : J → B} (a b : C) {n : ℕ}
    (hx : Steps (fun u v => hd u v = 1) n x y)
    (hw : Steps (fun u v => hd u v = 1) n w z) (hc : n = 0 → a = b) :
    Steps (combined V) n (x,w,a) (y,z,b) := by
  induction hx generalizing w a with
  | nil x =>
    cases hw
    rw [hc rfl]
    exact .nil _
  | cons he _ ih =>
    cases hw with
    | cons hf rest =>
      exact .cons (Or.inl ⟨he,hf⟩) (ih b rest (fun _ => rfl))

private lemma triangle {J A : Type} [Fintype J] (x y z : J → A) :
    hd x z ≤ hd x y + hd y z := by
  unfold hd
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_cases h : x i = y i
  · exact Or.inr (h ▸ hi)
  · exact Or.inl h

/-- The Hamming construction has exact diameter in `thm:diameter`. -/
theorem diameter {J A B C : Type} [Fintype J] [Nonempty A] [Nonempty B] [Nonempty C]
    (V : (J → B) × C → (J → B) × C → Prop) (ha : rich A) (hb : rich B)
    (hj : 2 ≤ Fintype.card J) :
    (∀ x y : (J → A) × (J → B) × C, Steps (combined V) (Fintype.card J) x y) ∧
      ∃ x y : (J → A) × (J → B) × C, ∀ n, Steps (combined V) n x y → Fintype.card J ≤ n := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨x,z,c⟩ ⟨y,w,e⟩
    exact combine V c e (hamming ha x y _ hj (card_le_univ _))
      (hamming hb z w _ hj (card_le_univ _)) (by omega)
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨c⟩ := ‹Nonempty C›
    obtain ⟨a', hne, _⟩ := ha a a
    have lower : ∀ x y : (J → A) × (J → B) × C, ∀ n,
        Steps (combined V) n x y → hd x.1 y.1 ≤ n := by
      intro x y n w
      induction w with
      | nil x => simp [hd]
      | @cons n x y z h _ ih =>
        have l : hd x.1 y.1 ≤ 1 := by
          rcases h with h|h
          · exact h.1.le
          · simp [h.1, hd]
        have t := triangle x.1 y.1 z.1
        omega
    refine ⟨(fun _ => a', fun _ => b, c), (fun _ => a, fun _ => b, c), ?_⟩
    intro n h
    simpa [hd, hne] using lower _ _ n h

end OrbitCuts
