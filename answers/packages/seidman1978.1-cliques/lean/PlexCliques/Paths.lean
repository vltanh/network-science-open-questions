module

public import PlexCliques.Basic

@[expose] public section
open Finset
noncomputable section

namespace PlexCliques

variable {n r : ℕ}

theorem chain_edge (x y : Fin n × Fin 6) :
    (chains n)ᶜ.Adj x y ↔
      x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := by
  rw [chains, compl_compl]

theorem plex_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : ∀ x, ∃ D : Finset V, #D ≤ d ∧ ∀ y, Gᶜ.Adj x y → y ∈ D) :
    Plex G (d + 1) := by
  classical
  apply (degree_iff _ d).mpr
  intro x
  obtain ⟨D,small,sub⟩ := h x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (card_le_card (fun y m ↦ sub y ((Gᶜ.mem_neighborFinset x y).mp m))).trans small

theorem chains_plex (n : ℕ) : Plex (chains n) 3 := by
  apply plex_neighbors (d := 2)
  rintro ⟨x,i⟩
  let a : Fin 6 := ⟨i.val - 1, by omega⟩
  let b : Fin 6 := ⟨min 5 (i.val + 1), by omega⟩
  refine ⟨{(x,a),(x,b)},(card_insert_le _ _).trans (by simp),?_⟩
  ·
    rintro ⟨y,j⟩ h
    rw [chain_edge] at h
    obtain ⟨rfl,e⟩ := h
    simp only [mem_insert,mem_singleton,Prod.mk.injEq,true_and]
    change i.val + 1 = j.val ∨ j.val + 1 = i.val at e
    rcases e with e | e
    · exact Or.inr (Fin.ext (by dsimp [b]; omega))
    · exact Or.inl (Fin.ext (by dsimp [a]; omega))

theorem ports_mem {x : Fin n × Fin 6} : x ∈ ports n ↔ x.2 = 2 := by
  rcases x with ⟨x,i⟩
  simp [ports,eq_comm]

theorem cut_half (n : ℕ) : Boundary (chains n) (firstHalf n) (ports n) := by
  constructor
  · intro x h
    change x.2.val < 3
    rw [ports_mem.mp h]
    decide
  · intro x a y b e
    change x.2.val < 3 at a
    change ¬y.2.val < 3 at b
    apply ports_mem.mpr
    have := (chain_edge x y).mp e
    apply Fin.ext
    change x.2.val = 2
    omega

theorem ports_card (n : ℕ) : #(ports n) = n := by
  have h : Function.Injective (fun x : Fin n ↦ (x,(2 : Fin 6))) :=
    fun _ _ e ↦ (Prod.mk.inj e).1
  rw [ports,card_image_of_injective _ h, card_univ, Fintype.card_fin]

/-- The left words, in index order, are 101, 010 and 100. -/
abbrev pre (a : Fin 3) (i : Fin 6) : Prop :=
  (i = 0 ∧ a ≠ 1) ∨ (i = 1 ∧ a = 1) ∨ (i = 2 ∧ a = 0)

/-- The right words are 001, 010 and 101. -/
abbrev post (a : Fin 3) (i : Fin 6) : Prop :=
  (i = 3 ∧ a = 2) ∨ (i = 4 ∧ a = 1) ∨ (i = 5 ∧ a ≠ 1)

abbrev entry (a b : Fin 3) : Prop :=
  ∀ i : Fin 6, (pre a i ∨ post b i) ↔
    ¬∃ j : Fin 6, (pre a j ∨ post b j) ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val)

set_option maxRecDepth 2000 in
set_option synthInstance.maxSize 4096 in
theorem word_table : ∀ a b : Fin 3, entry a b ↔
    a ≤ b ∧ b.val ≤ a.val + 1 := by
  unfold entry pre post
  simp only [not_exists]
  decide

def prefixRows (s : Fin r → Fin n → Fin 3) (i : Fin r) : Set (Fin n × Fin 6) :=
  {x | pre (s i x.1) x.2}

def suffixRows (s : Fin r → Fin n → Fin 3) (i : Fin r) : Set (Fin n × Fin 6) :=
  {x | post (s i x.1) x.2}

/-- **Lemma 5** (`lem:table`). The acceptance test for products of path words. -/
theorem table (s t : Fin r → Fin n → Fin 3) :
    Accept (chains n) (firstHalf n) (prefixRows s) (suffixRows t) ↔
      ∀ i x, s i x ≤ t i x ∧ (t i x).val ≤ (s i x).val + 1 := by
  have e (i : Fin r) (x : Fin n) (p : Fin 6) :
      hit (chains n) (prefixRows s i ∪ suffixRows t i) (x,p) ↔
      ∃ j : Fin 6, (pre (s i x) j ∨ post (t i x) j) ∧
        (p.val + 1 = j.val ∨ j.val + 1 = p.val) := by
    constructor
    · rintro ⟨⟨y,j⟩,h,adj⟩
      rw [chain_edge] at adj
      obtain ⟨rfl,u⟩ := adj
      exact ⟨j,h,u⟩
    · rintro ⟨j,h,u⟩
      exact ⟨(x,j),h,(chain_edge _ _).mpr ⟨rfl,u⟩⟩
  constructor
  · intro h i x
    apply (word_table _ _).mp
    intro p
    have k := local_iff.mp (h i).2.2 (x,p)
    rw [e] at k
    exact k
  · intro h i
    refine ⟨?_,?_,local_iff.mpr ?_⟩
    · rintro ⟨x,p⟩ m
      change p.val < 3
      change pre (s i x) p at m
      rcases m with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · rintro ⟨x,p⟩ m
      change ¬p.val < 3
      change post (t i x) p at m
      rcases m with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · rintro ⟨x,p⟩
      rw [e]
      exact (word_table _ _).mpr (h i x) p

/-- **Theorem 6** (`thm:sharp-cover`). Even overlapping rectangles need the full
    number of boundary labels on complements of disjoint paths. -/
theorem sharpCover (n r : ℕ) :
    Plex (chains n) 3 ∧ Boundary (chains n) (firstHalf n) (ports n) ∧ #(ports n) = n ∧
    ∀ {M : Type} [Fintype M]
      (L R : M → (Fin r → Set (Fin n × Fin 6)) → Prop),
      Cover (chains n) (firstHalf n) L R → 3 ^ (r * n) ≤ Fintype.card M := by
  refine ⟨chains_plex n, cut_half n, ports_card n,?_⟩
  intro M _ L R h
  have diagonal (s : Fin r → Fin n → Fin 3) :
      ∃ m, L m (prefixRows s) ∧ R m (suffixRows s) := by
    apply (h _ _).mp
    exact (table s s).mpr (fun _ _ ↦ ⟨le_rfl,Nat.le_succ _⟩)
  choose f left right using diagonal
  have le {s t : Fin r → Fin n → Fin 3} (eq : f s = f t) (i : Fin r) (x : Fin n) :
      s i x ≤ t i x := by
    have q : R (f s) (suffixRows t) := eq.symm ▸ right t
    exact ((table s t).mp ((h _ _).mpr ⟨f s,left s,q⟩) i x).1
  have inj : Function.Injective f := by
    intro s t e
    funext i x
    exact le_antisymm (le e i x) (le e.symm i x)
  simpa only [Fintype.card_fun,Fintype.card_fin, ← pow_mul, Nat.mul_comm n r] using
    Fintype.card_le_of_injective f inj

end PlexCliques
