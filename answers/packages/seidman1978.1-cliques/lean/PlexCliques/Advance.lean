module

public import PlexCliques.Cut

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V I : Type} {G : SimpleGraph V} {S A B : Set V} {X Y : Finset V}
  {x z : V} {s : I → X → Fin 3}

theorem mark_congr (e : mark G A z = mark G B z) :
    (z ∈ A ↔ z ∈ B) ∧ (z ∉ B → (hit G A z ↔ hit G B z)) := by
  have eq : z ∈ A ↔ z ∈ B := by rw [← selected (G := G), ← selected (G := G),e]
  refine ⟨eq,?_⟩
  intro no
  have y : (z ∉ A ∧ ¬hit G A z) ↔ (z ∉ B ∧ ¬hit G B z) := by
    rw [← waiting, ← waiting,e]
  simpa [eq,no] using y.not

theorem hit_insert : hit G (insert x A) z ↔ Gᶜ.Adj z x ∨ hit G A z := by
  simp [hit,or_and_right,exists_or]

theorem mark_insert (e : mark G A z = mark G B z) (x : V) :
    mark G (insert x A) z = mark G (insert x B) z := by
  obtain ⟨mem,hitEq⟩ := mark_congr e
  by_cases h : z ∈ B
  · simp [mark,mem,h]
  · simp [mark,mem,h,hit_insert,hitEq h]

/-- Include the new vertex in precisely the rows in U. -/
def push (A : I → Set V) (x : V) (U : Set I) (i : I) : Set V :=
  if i ∈ U then insert x (A i) else A i

theorem same_hit (cut : Boundary G S X) (hx : x ∉ S)
    {A B : I → Set V} (a : Left G S X s A) (b : Left G S X s B) (i : I) :
    hit G (A i) x → hit G (B i) x := by
  rintro ⟨y,hy,e⟩
  let z : X := ⟨y,cut.2 y ((a i).1 hy) x hx e.symm⟩
  have eq := ((a i).2.2.2 z).symm.trans ((b i).2.2.2 z)
  exact ⟨y,(mark_congr eq).1.mp hy,e⟩

theorem step_of (cut : Boundary G S X) (hx : x ∉ S) (hy : Y ⊆ insert x X)
    {A B : I → Set V} (a : Left G S X s A) (b : Left G S X s B)
    (U : Set I) (t : I → Y → Fin 3) (h : Left G (insert x S) Y t (push A x U)) :
    Left G (insert x S) Y t (push B x U) := by
  intro i
  obtain ⟨sub,ok,done,_⟩ := b i
  have missA : x ∉ A i := fun q ↦ hx ((a i).1 q)
  have missB : x ∉ B i := fun q ↦ hx (sub q)
  have add : hit G (A i) x ↔ hit G (B i) x :=
    ⟨same_hit cut hx a b i,same_hit cut hx b a i⟩
  have updated (z : V) (hz : z ∈ insert x X) :
      mark G (push A x U i) z = mark G (push B x U i) z := by
    have old : mark G (A i) z = mark G (B i) z := by
      rcases mem_insert.mp hz with rfl | m
      · simp [mark,missA,missB,add]
      · exact ((a i).2.2.2 ⟨z,m⟩).symm.trans ((b i).2.2.2 ⟨z,m⟩)
    by_cases j : i ∈ U
    · simpa [push,j] using mark_insert old x
    · simpa [push,j] using old
  refine ⟨?_,?_,?_,fun z ↦ ((h i).2.2.2 z).trans (updated z (hy z.property))⟩
  · unfold push
    split
    · exact Set.insert_subset_insert sub
    · exact sub.trans (Set.subset_insert x S)
  · by_cases j : i ∈ U
    · have na : ¬hit G (A i) x := by
        have c := (h i).2.1
        simp only [push,ite_eq_left j] at c
        exact fun e ↦ clique_iff.mp c x (Set.mem_insert x _) (hit_mono (Set.subset_insert _ _) e)
      rw [push,ite_eq_left j]
      apply ok.insert
      intro y m ne
      by_contra out
      exact na (add.mpr ⟨y,m,ne,out⟩)
    · simpa [push,j] using ok
  · intro z m gone outside
    by_cases hz : z ∈ insert x X
    · obtain ⟨eq,q⟩ := mark_congr (updated z hz)
      exact (q outside).mp ((h i).2.2.1 z m gone (mt eq.mp outside))
    · have inc : B i ⊆ push B x U i := by
        unfold push
        split
        · exact Set.subset_insert _ _
        · exact Set.Subset.rfl
      obtain ⟨ne,nx⟩ := not_or.mp (mt mem_insert.mpr hz)
      exact hit_mono inc (done z (Or.resolve_left m ne) nx (mt (@inc z) outside))

/-- **Lemma 4** (`lem:advance`). The same boundary labels give the same
    transition for every choice of rows receiving the next vertex. -/
theorem advance (cut : Boundary G S X) (hx : x ∉ S) (hy : Y ⊆ insert x X)
    {A B : I → Set V} (a : Left G S X s A) (b : Left G S X s B)
    (U : Set I) (t : I → Y → Fin 3) :
    Left G (insert x S) Y t (push A x U) ↔ Left G (insert x S) Y t (push B x U) :=
  ⟨step_of cut hx hy a b U t,step_of cut hx hy b a U t⟩

end PlexCliques
