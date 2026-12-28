module

public import ClanBounds.Walk

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ClanBounds

variable {V : Type}

variable {G : SimpleGraph V} {S U : Set V} {x y : V} {k : ℕ}

theorem adjoining (hk : 0 < k) (h : x ∈ S) (e : G.Adj x y) (hin : insert y S ⊆ U)
    (d : ∀ a ∈ S, ∀ b ∈ S, Near G U a b (k-1)) :
    ∀ a ∈ insert y S, ∀ b ∈ insert y S, Near G U a b k := by
  have hy : y ∈ U := hin (Set.mem_insert y S)
  have out (z) (hz : z ∈ S) : Near G U y z k := by
    rw [← Nat.sub_add_cancel hk]
    exact ⟨hy, x, Or.inr e.symm, d x h z hz⟩
  rintro a (rfl | ha) b (rfl | hb)
  · exact stay hy _ _
  · exact out b hb
  · exact (out a ha).symm
  · exact (d a ha b hb).pad (by omega)

/-- A boundary edge forces both diameter constraints to bind. See `lem:tight`. -/
theorem tight {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (h : Clan G S m n) (b : Boundary G S) :
    ¬ Ambient G S (n-1) ∧ ¬ Inside G S (m-1) := by
  obtain ⟨x,hx,y,hy,e⟩ := b
  obtain ⟨hn,hm,_,_,_,ma,mi⟩ := h
  constructor
  · intro ha
    exact hy (ma (insert y S) (Set.subset_insert y S)
      (adjoining hn hx e (Set.subset_univ _) ha) (Set.mem_insert y S))
  · intro hi
    exact hy (mi (insert y S) (Set.subset_insert y S)
      (adjoining (lt_of_lt_of_le hn hm) hx e (Set.Subset.refl _)
        fun a ha b hb => (hi a ha b hb).liftSet (Set.subset_insert y S)) (Set.mem_insert y S))

/-- Without a boundary edge the internal bound at the smaller scale suffices. See `lem:closed`. -/
theorem closed {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (hn : 0 < n) (hm : n ≤ m) (hs : S.Nonempty) (hb : ¬ Boundary G S) :
    Clan G S m n ↔ Inside G S n := by
  constructor
  · intro hc x hx y hy
    exact (hc.2.2.2.1 x hx y hy).restrictClosed hx hb
  · intro h
    obtain ⟨x,hx⟩ := hs
    refine ⟨hn,hm,⟨x,hx⟩,?_,?_,?_,?_⟩
    · intro a ha b hb'
      exact (h a ha b hb').liftSet (Set.subset_univ _)
    · intro a ha b hb'
      exact (h a ha b hb').pad hm
    · intro U hU hu y hy
      exact ((hu x (hU hx) y hy).restrictClosed hx hb).symm.start
    · intro U hU hu y hy
      exact ((hu x (hU hx) y hy).restrictClosed hx hb).symm.start

/-- Rooted balls force a strict upper bound on the larger scale. See `thm:ceiling`. -/
theorem ceiling {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (h : Clan G S m n) (b : Boundary G S) (hgap : n < m) :
    m + 2 ≤ 2*n := by
  have ht := (tight h b).2
  obtain ⟨hn,_,_,ha,hi,_,mi⟩ := h
  by_contra hn'
  apply ht
  intro x hx y hy
  let U : Set V := {z | z ∈ S ∨ Near G Set.univ z x (n-1)}
  have hS : S ⊆ U := fun _ hz => Or.inl hz
  have hB : ∀ z, Near G Set.univ z x (n-1) → z ∈ U := fun _ h => Or.inr h
  have root (z) (hz : z ∈ S) : Near G U z x n := by
    have hh := ha z hz x hx
    rw [← Nat.sub_add_cancel hn] at hh ⊢
    exact hh.down (hS hz) hB
  have hU : U ⊆ S := by
    apply mi U hS
    rintro a (ha' | ha') c (hc | hc)
    · exact (hi a ha' c hc).liftSet hS
    · exact ((root a ha').trans (hc.ball hB).symm).pad (by omega)
    · exact ((ha'.ball hB).trans (root c hc).symm).pad (by omega)
    · exact ((ha'.ball hB).trans (hc.ball hB).symm).pad (by omega)
  exact ((root y hy).symm.liftSet hU).pad (by omega)

end ClanBounds
