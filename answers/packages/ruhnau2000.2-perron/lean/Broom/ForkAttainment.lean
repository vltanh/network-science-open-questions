module

public import Broom.ForkTopology

@[expose] public section
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o a b : V} {L : Finset V} {p : ℕ → V} {i : ℕ} {x : ℝ} {w : V → ℝ}

lemma BroomPrefix.cover (B : BroomPrefix G o L p i) (hn : Fintype.card V = i+8)
    (hab : a ≠ b) (ha : a ∉ L) (hb : b ∉ L)
    (free : ∀ j, j ≤ i → a ≠ p j ∧ b ≠ p j)
    (la : G.neighborFinset a = {p i}) (lb : G.neighborFinset b = {p i})
    (v : V) : v ∈ L ∨ v = a ∨ v = b ∨ ∃ j ≤ i, v = p j := by
  have aa : G.Adj (p i) a := ((G.mem_neighborFinset a _).mp (la ▸ mem_singleton_self _)).symm
  have ab : G.Adj (p i) b := ((G.mem_neighborFinset b _).mp (lb ▸ mem_singleton_self _)).symm
  have t := ((B.tipSet hab ha hb free aa ab).2 hn).1
  by_cases h : ∃ j ≤ i, v = p j
  · exact Or.inr (Or.inr (Or.inr h))
  simp only [not_exists,not_and] at h
  by_cases e : v ∈ L
  · exact Or.inl e
  have hv := mem_prefixRest.mpr (show v ∉ L ∧ ∀ j, j < i → v ≠ p j from
    ⟨e, fun j hj => h j hj.le⟩)
  rw [t,mem_insert,mem_insert,mem_singleton] at hv
  exact Or.inr ((hv.resolve_left (h _ le_rfl)).imp_right Or.inl)

lemma RootFork.connected (F : RootFork G o i) : G.Connected := by
  obtain ⟨hn,L,p,a,b,B,hab,ha,hb,free,la,lb,_⟩ := F
  have chain (j : ℕ) (hj : j ≤ i) : G.Reachable o (p j) := by
    induction j with
    | zero => rw [B.root]
    | succ j ih => exact (ih (by omega)).trans (B.adj hj).reachable
  rw [connected_iff_exists_forall_reachable]
  refine ⟨o,fun v => ?_⟩
  rcases B.cover hn hab ha hb free la lb v with h|rfl|rfl|⟨j,hj,rfl⟩
  · exact ((G.mem_neighborFinset v _).mp (B.leaf v h ▸ mem_singleton_self _)).symm.reachable
  · exact (chain i le_rfl).trans
      ((G.mem_neighborFinset _ _).mp (la ▸ mem_singleton_self _)).symm.reachable
  · exact (chain i le_rfl).trans
      ((G.mem_neighborFinset _ _).mp (lb ▸ mem_singleton_self _)).symm.reachable
  · exact chain _ hj

lemma BroomPrefix.highRadius (B : BroomPrefix G o L p i) (E : UnitMass G x w) :
    2 < x := by
  have s := E.equation o
  have xp : 0 < x := by
    apply (mul_pos_iff_of_pos_right (E.pos o)).mp
    rw [← s]
    apply sum_pos (fun v _ => E.pos v)
    rw [B.neighbors]
    exact insert_nonempty _ _
  have sq : 6 ≤ x^2 := by
    have eq := sum_le_sum (s := G.neighborFinset o)
      (f := fun _ => w o) (g := fun v => x*w v) (by
        intro v hv
        rw [← E.equation]
        exact single_le_sum (f := w) (fun i _ => (E.pos i).le)
          ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset o v).mp hv).symm))
    have len := B.len
    rw [← mul_sum,s,sum_const,nsmul_eq_mul,B.neighbors,
      card_insert_of_notMem (B.off _ (by omega)),B.leaves] at eq
    norm_num at eq
    apply (mul_le_mul_iff_left₀ (E.pos o)).mp
    linarith
  nlinarith

lemma RootFork.peak (F : RootFork G o i) (E : UnitMass G x w) :
    ∀ v, w v ≤ w o := by
  obtain ⟨hn,L,p,a,b,B,hab,ha,hb,free,la,lb,last⟩ := F
  have len := B.len
  have xp := B.highRadius E
  obtain ⟨v,_,max⟩ := univ.exists_max_image w ⟨o,mem_univ _⟩
  have m (y : V) := max y (mem_univ y)
  have high : 2*w v < x*w v := mul_lt_mul_of_pos_right xp (E.pos v)
  have eq := E.equation v
  rw [← eq] at high
  have goal : v = o := by
    rcases B.cover hn hab ha hb free la lb v with h|rfl|rfl|⟨j,hj,rfl⟩
    · rw [B.leaf _ h,sum_singleton] at high
      linarith [m o, E.pos v]
    · rw [la,sum_singleton] at high
      linarith [m (p i), E.pos v]
    · rw [lb,sum_singleton] at high
      linarith [m (p i), E.pos v]
    · by_cases e : j = i
      · subst j
        have za := E.equation a
        have zb := E.equation b
        rw [la,sum_singleton] at za
        rw [lb,sum_singleton] at zb
        obtain ⟨ne1,ne2⟩ := free (i-1) (by omega)
        rw [last,sum_insert (show p (i-1) ∉ ({a,b}:Finset V) by simp [ne1.symm,ne2.symm]),
          sum_pair hab] at high
        linarith [mul_lt_mul_of_pos_right xp (E.pos a),mul_lt_mul_of_pos_right xp (E.pos b),
          m (p (i-1))]
      cases j with
      | zero => exact B.root
      | succ j =>
        have ne : p j ≠ p (j+2) := fun e =>
          (show j ≠ j+2 by omega) (B.inj (show j ≤ i by omega) (show j+2 ≤ i by omega) e)
        rw [B.path j (by omega),sum_pair ne] at high
        linarith [m (p j), m (p (j+2))]
  exact fun u => (m u).trans_eq (congrArg w goal)

private lemma shape (i : ℕ) (hi : 2 ≤ i) : RootFork (forkGraph i) (.inr 0) i := by
  let L : Finset (Fin 7 ⊕ Fin (i+1)) :=
    (univ.filter (fun k : Fin 7 => k.val < 5)).map Function.Embedding.inl
  let p : ℕ → Fin 7 ⊕ Fin (i+1) := fun j => .inr ⟨min j i, by omega⟩
  have size : Fintype.card (Fin 7 ⊕ Fin (i+1)) = i+8 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have B : BroomPrefix (forkGraph i) (.inr 0) L p i := by
    refine ⟨hi,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold L
      rw [card_map]
      decide
    · simp [p]
    · ext v
      rw [mem_neighborFinset,forkGraph,fromRel_adj]
      cases v with
      | inl k => simp [L,p,mem_map]; omega
      | inr j => simp [L,p,mem_map,Fin.ext_iff,-Fin.val_eq_zero_iff]; omega
    · intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
      have h : k.val < 5 := (mem_filter.mp hk).2
      ext u
      rw [mem_neighborFinset,forkGraph,fromRel_adj]
      cases u <;> simp [h,Fin.ext_iff,-Fin.val_eq_zero_iff]
    · intro j hj k hk e
      simp only [Set.mem_Iic] at hj hk
      simp [p,Fin.ext_iff] at e
      omega
    · intro j _
      simp [L,p,mem_map]
    · intro j hj
      ext u
      rw [mem_neighborFinset,forkGraph,fromRel_adj]
      cases u <;> simp [p,Fin.ext_iff] <;> (try split_ifs) <;> omega
  refine ⟨size,L,p,.inl 5,.inl 6,B,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [L,mem_map]
  · simp [L,mem_map]
  · intro j _
    simp [p]
  · ext u
    rw [mem_neighborFinset,forkGraph,fromRel_adj]
    cases u <;> simp [p,Fin.ext_iff]
  · ext u
    rw [mem_neighborFinset,forkGraph,fromRel_adj]
    cases u <;> simp [p,Fin.ext_iff]
  · ext u
    rw [mem_neighborFinset,forkGraph,fromRel_adj]
    cases u <;> simp [p,Fin.ext_iff] <;> omega

/-- The explicit forked broom admits a positive eigenvector attaining its
largest entry at the root. See `lem:forkshape`. -/
theorem forkAttainment (i : ℕ) (hi : 2 ≤ i) :
    Fintype.card (Fin 7 ⊕ Fin (i+1)) = i+8 ∧ (forkGraph i).Connected ∧
    RootFork (forkGraph i) (.inr 0) i ∧
    ∃ (x : ℝ) (w : Fin 7 ⊕ Fin (i+1) → ℝ), Peak (forkGraph i) (.inr 0) x w := by
  have F := shape i hi
  obtain ⟨x,w,E⟩ := perronExists _ F.connected
  exact ⟨F.1,F.connected,F,x,_,(E.atPeak (F.peak E)).1⟩

end Broom
