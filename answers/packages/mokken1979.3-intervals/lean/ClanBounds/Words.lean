module

public import ClanBounds.Potential

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ClanBounds

variable {V : Type}

variable {m n : ℕ}

theorem topDist {x y : Word m} (h : ∀ i, x i ≠ y i) : hammingDist x y = m := by
  simp [hammingDist, h]

theorem spare (a b c d : Fin 5) : ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
  let s : Finset (Fin 5) := {a,b,c,d}
  have h₁ := card_insert_le a ({b,c,d} : Finset (Fin 5))
  have h₂ := card_insert_le b ({c,d} : Finset (Fin 5))
  have h₃ := card_insert_le c ({d} : Finset (Fin 5))
  have h : s.card < (univ : Finset (Fin 5)).card := by
    simp only [s, card_univ, Fintype.card_fin]
    rw [card_singleton] at h₃
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨j, by simpa [s] using hj⟩

/-- Choose a word antipodal to every prescribed word. See `lem:antipode`. -/
theorem antipode {m : ℕ} (a b c d : Word m) :
    ∃ w : Word m, hammingDist w a = m ∧ hammingDist w b = m ∧
      hammingDist w c = m ∧ hammingDist w d = m := by
  choose w hw using fun i => spare (a i) (b i) (c i) (d i)
  exact ⟨w, topDist (fun i => (hw i).1), topDist (fun i => (hw i).2.1),
    topDist (fun i => (hw i).2.2.1), topDist (fun i => (hw i).2.2.2)⟩

theorem cap (a b : Word m) : hammingDist a b ≤ m := by
  simpa using (hammingDist_le_card_fintype (x := a) (y := b))

theorem inBase (a : Word m) : Sum.inl a ∈ Base m n := ⟨a, rfl⟩

theorem baseWalk (k : ℕ) (a b : Word m) (h : hammingDist a b ≤ k) :
    Near (host m n) (Base m n) (.inl a) (.inl b) k := by
  induction k generalizing a with
  | zero =>
    have : a = b := eq_of_hammingDist_eq_zero (by omega)
    subst a
    exact stay (inBase b) _ _
  | succ k ih =>
    by_cases eq : a = b
    · subst a
      exact stay (inBase b) _ _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    let z : Word m := Function.update a i (b i)
    have zi : z i = b i := by simp [z]
    have zj (j : Fin m) (hne : j ≠ i) : z j = a j := Function.update_of_ne hne _ _
    have short : hammingDist z b < hammingDist a b := by
      apply card_lt_card
      apply (ssubset_iff_of_subset ?_).2
      · exact ⟨i,by simp [hi],by simp [zi]⟩
      · intro j hj
        rw [mem_filter] at hj ⊢
        by_cases e : j = i
        · subst j
          exact False.elim (hj.2 zi)
        · rw [← zj j e]
          exact hj
    have step : hammingDist a z = 1 := by
      have e : (univ.filter fun j => a j ≠ z j) = {i} := by
        ext j
        by_cases hji : j = i
        · subst j
          simp [zi,hi]
        · simp [zj j hji,hji]
      rw [hammingDist, e, card_singleton]
    exact ⟨inBase a, .inl z, Or.inr step, ih z (by omega)⟩

theorem segment (p : Pair m) (i : Index n) :
    Near (host m n) Set.univ (.inr (p,i)) (.inl p.1) (i.val+1) := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero =>
    exact ⟨Set.mem_univ _, .inl p.1, Or.inr (Or.inl ⟨rfl,rfl⟩), stay (Set.mem_univ _) _ _⟩
  | succ i ih =>
    have hi' : i < n-1 := by omega
    exact ⟨Set.mem_univ _, .inr (p,⟨i,hi'⟩), Or.inr ⟨rfl,Or.inr rfl⟩, ih hi'⟩

theorem bridge (hn : 2 ≤ n) (a b : Word m) :
    Near (host m n) Set.univ (.inl a) (.inl b) n := by
  let i : Index n := ⟨n-2, by omega⟩
  have e : i.val + 2 = n := by simp only [i]; omega
  apply Near.symm
  have p := segment (a,b) i
  apply Near.pad (k := i.val+2) _ e.le
  exact ⟨Set.mem_univ _,.inr ((a,b),i),Or.inr (Or.inr ⟨e,rfl⟩),p⟩

theorem radial (w : Word m) : smooth (hammingDist w) := by
  intro a b e
  have := hammingDist_triangle_right w a b
  omega

/-- The base is internally bounded and maximal at the ambient scale. See `thm:ground`. -/
theorem ground {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    Inside (host m n) (Base m n) m ∧ Ambient (host m n) (Base m n) n ∧
      ∀ U, Base m n ⊆ U → Ambient (host m n) U n → U ⊆ Base m n := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact baseWalk m a b (cap a b)
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact bridge hn a b
  · rintro U hU ha (x | ⟨p,i⟩) hx
    · exact inBase x
    obtain ⟨w,h₁,h₂,_,_⟩ := antipode p.1 p.2 p.1 p.2
    let f := fun a => min n (hammingDist w a)
    have hS : smooth f := by
      intro a b e
      have := radial w a b e
      unfold f
      omega
    have hF : fits (@Set.univ (Label m n)) f := by
      intro q _
      unfold f
      omega
    have hc := control (ha _ hx _ (hU (inBase w))) hS hF (fun _ => False)
    have hf : Full (@Set.univ (Label m n)) p := fun _ => Set.mem_univ _
    simp [raise,height,hf,f,h₁,h₂,min_eq_left hm] at hc
    omega

end ClanBounds
