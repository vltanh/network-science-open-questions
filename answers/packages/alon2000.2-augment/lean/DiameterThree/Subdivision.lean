module

public import DiameterThree.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

def extend (G : SimpleGraph V) (o u : V) (cut : Bool) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v | some v, none => v = o ∨ v = u
    | some v, some w => G.Adj v w ∧ (cut = false ∨
      ((v ≠ o ∨ w ≠ u) ∧ (v ≠ u ∨ w ≠ o)))
  symm := by
    constructor
    rintro (_|v) (_|w) <;> simp only
    · tauto
    · tauto
    · tauto
    · rw [G.adj_comm]; tauto
  loopless := by constructor; rintro (_|v) <;> simp

omit [Fintype V] in
lemma extend_reach {G : SimpleGraph V} (o u : V) (hc : G.Connected) :
    (extend G o u true).Connected := by
  let K := extend G o u true
  have go : K.Adj (some o) none := Or.inl rfl
  have gu : K.Adj (some u) none := Or.inr rfl
  have near {v w : V} (a : G.Adj v w) : K.Reachable (some v) (some w) := by
    by_cases b : (v ≠ o ∨ w ≠ u) ∧ (v ≠ u ∨ w ≠ o)
    · exact SimpleGraph.Adj.reachable ⟨a, Or.inr b⟩
    push Not at b
    by_cases e : v = o ∧ w = u
    · rcases e with ⟨rfl,rfl⟩
      exact go.reachable.trans gu.symm.reachable
    have f : v = u ∧ w = o := by tauto
    rcases f with ⟨rfl,rfl⟩
    exact gu.reachable.trans go.symm.reachable
  have old (v w : V) : K.Reachable (some v) (some w) := by
    obtain ⟨p⟩ := hc.preconnected v w
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (near h).trans ih
  have link (v : Option V) : K.Reachable v (some o) := by
    cases v with
    | none => exact go.symm.reachable
    | some v => exact old v o
  exact ⟨fun v w => (link v).trans (link w).symm⟩

lemma extend_degree {G : SimpleGraph V} {D : ℕ} (hd : Bounded G D)
    (hD : 2 ≤ D) {o u : V} (e : G.Adj o u) : Bounded (extend G o u true) D := by
  let K := extend G o u true
  intro v
  change K.degree v ≤ D
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | none =>
    have h : K.neighborFinset none ⊆ {some o,some u} := by
      rintro (_|v) h <;> rw [SimpleGraph.mem_neighborFinset] at h
      · exact False.elim h
      · simpa using (show v = o ∨ v = u from h)
    exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp; exact hD))
  | some v =>
    let f := fun w : V => if (v=o ∧ w=u) ∨ (v=u ∧ w=o) then none else some w
    have sub : K.neighborFinset (some v) ⊆ (G.neighborFinset v).image f := by
      rintro (_|w) h
      · change (none : Option V) ∈ _ at h
        rw [SimpleGraph.mem_neighborFinset] at h
        change v = o ∨ v = u at h
        rcases h with rfl|rfl
        · exact mem_image.mpr ⟨u,(G.mem_neighborFinset _ _).mpr e,by simp [f]⟩
        · exact mem_image.mpr ⟨o,(G.mem_neighborFinset _ _).mpr e.symm,by simp [f]⟩
      · rw [SimpleGraph.mem_neighborFinset] at h
        simp [K,extend] at h
        exact mem_image.mpr ⟨w,(G.mem_neighborFinset _ _).mpr h.1,by simp [f]; tauto⟩
    exact (card_le_card sub).trans (card_image_le.trans ((G.card_neighborFinset_eq_degree v).trans_le (hd v)))

omit [Fintype V] in
lemma step_reach {G : SimpleGraph V} {i j : V} (a : Step G i j) : G.Reachable i j := by
  rcases a with rfl|e
  · exact SimpleGraph.Reachable.refl _
  · exact e.reachable

omit [Fintype V] in
lemma three_conn {G : SimpleGraph V} [Nonempty V] (hr : Three G) : G.Connected := by
  constructor
  intro i j
  obtain ⟨v,w,a,b,c⟩ := hr i j
  exact (step_reach a).trans ((step_reach b).trans (step_reach c))

private lemma grow (k D : ℕ) (hD : 2 ≤ D)
    (V : Type) [Fintype V] (G R : SimpleGraph V) (o u : V) (B : Finset V)
    (hd : Bounded G D) (hc : G.Connected) (e : G.Adj o u)
    (hr : Three R) (ht : ∀ x, ∃ v, Step R x v ∧ Step R v o)
    (hs : ∀ x y, R.Adj x y → G.Adj x y ∨ (x = o ∧ y ∈ B) ∨ (y = o ∧ x ∈ B)) :
    ConnectedWitness (Fintype.card V + k) D (B.card + k) := by
  induction k generalizing V with
  | zero =>
    simp only [Nat.add_zero]
    have sub : R ≤ G ⊔ (R \ G) := by
      intro x y a
      by_cases b : G.Adj x y
      · exact Or.inl b
      · exact Or.inr ⟨a,b⟩
    have up {i j} (t : Step R i j) : Step (G ⊔ (R \ G)) i j := t.imp_right (fun z => sub z)
    refine ⟨V,inferInstance,G,R \ G,rfl,hd,hc,fun _ _ h => h.2, cost o B _ ?_,?_⟩
    · exact fun x y a => (hs x y a.1).resolve_left a.2
    · intro i j
      obtain ⟨v,w,a,b,c⟩ := hr i j
      exact ⟨v,w,up a,up b,up c⟩
  | succ k ih =>
    let K := extend G o u true
    let T := extend R o u false
    let C := insert (some u) (B.image some)
    have hK : Bounded K D := extend_degree hd hD e
    have up {v w} (a : Step R v w) : Step T (some v) (some w) :=
      a.imp (congrArg some) (fun t => ⟨t, Or.inl rfl⟩)
    have lift (v) : ∃ w, Step T (some v) (some w) ∧ Step T (some w) (some o) := by
      obtain ⟨w,a,b⟩ := ht v
      exact ⟨w,up a,up b⟩
    have hT : Three T := by
      apply cover T R hr some (some o) (fun _ _ => up) _ lift
      rintro (_|v)
      · exact Or.inr (.inr (.inl rfl))
      · exact Or.inl ⟨v,rfl⟩
    have mid (x : Option V) : ∃ v, Step T x v ∧ Step T v (some o) := by
      cases x with
      | none => exact ⟨none,.inl rfl,.inr (.inl rfl)⟩
      | some v =>
        obtain ⟨w,a,b⟩ := lift v
        exact ⟨some w,a,b⟩
    have spec (x y) : T.Adj x y → K.Adj x y ∨
        (x = some o ∧ y ∈ C) ∨ (y = some o ∧ x ∈ C) := by
      rintro z
      cases x <;> cases y
      · exact False.elim z
      · exact Or.inl z
      · exact Or.inl z
      · rename_i v w
        have a : R.Adj v w := z.1
        by_cases m : v=o ∧ w=u
        · exact .inr (.inl ⟨congrArg some m.1,by simp [C,m.2]⟩)
        by_cases l : v=u ∧ w=o
        · exact .inr (.inr ⟨congrArg some l.2,by simp [C,l.1]⟩)
        rcases hs v w a with t|⟨h,j⟩|⟨h,j⟩
        · exact .inl ⟨t,.inr (by tauto)⟩
        · exact .inr (.inl ⟨congrArg some h,mem_insert_of_mem (mem_image_of_mem _ j)⟩)
        · exact .inr (.inr ⟨congrArg some h,mem_insert_of_mem (mem_image_of_mem _ j)⟩)
    have t := ih (Option V) K T (some o) none C hK (extend_reach o u hc) (.inl rfl) hT mid spec
    rw [Fintype.card_option,show Fintype.card V + 1 + k = Fintype.card V + (k+1) by omega] at t
    obtain ⟨W,inst,X,Y,a,b,c,d,f,g⟩ := t
    have le : #C ≤ #B+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    exact ⟨W,inst,X,Y,a,b,c,d,by omega,g⟩

/-- Subdivision at a core vertex and restoration by one spoke per new vertex. See `lem:spokes`. -/
theorem spokesTransfer (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hd : Bounded G D) (hr : Three G) (ho : 2 ≤ Fintype.card V)
    (o : V) (B : Finset V) (hb : Spokes G o B) (k : ℕ) :
    ConnectedWitness (Fintype.card V + k) D (B.card + k) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp ho
  have adj : ∃ u, G.Adj o u := by
    obtain ⟨x,e⟩ := exists_ne o
    obtain ⟨u,v,a,b,c⟩ := hr o x
    rcases a with rfl | a
    · rcases b with rfl|b
      · exact ⟨x,c.resolve_left (Ne.symm e)⟩
      · exact ⟨v,b⟩
    · exact ⟨u,a⟩
  obtain ⟨u,e⟩ := adj
  let J := SimpleGraph.fromRel (fun v w : V => v=o ∧ w ∈ B)
  let R := G ⊔ J
  have up {v w} (t : Step G v w) : Step R v w :=
    t.imp_right fun z => Or.inl z
  apply grow k D hD V G R o u B hd (three_conn hr) e
  · intro i j
    obtain ⟨v,w,a,b,c⟩ := hr i j
    exact ⟨v,w,up a,up b,up c⟩
  · intro i
    obtain ⟨v,a,b⟩ := hb i
    refine ⟨v,up a,?_⟩
    rcases b with b|b
    · exact up b
    by_cases z : v=o
    · exact Or.inl z
    exact Or.inr (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨z,.inr ⟨rfl,b⟩⟩))
  · exact fun _ _ a => a.imp_right (fun z => ((SimpleGraph.fromRel_adj _ _ _).mp z).2)

/-- The second layer supplies spokes at cost at most D(D−1). See `thm:connected`. -/
theorem connectedTransfer (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hd : Bounded G D) (hr : Three G) (ho : 2 ≤ Fintype.card V) (k : ℕ) :
    ConnectedWitness (Fintype.card V + k) D (D*(D-1) + k) := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let B := (G.neighborFinset o).biUnion fun i => (G.neighborFinset i).erase o
  have t : #B ≤ D*(D-1) := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (D-1) _).trans
    · rw [smul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (hd o)
    intro i h
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd i) 1
  have b : Spokes G o B := by
    intro i
    obtain ⟨v,w,a,c,f⟩ := hr i o
    refine ⟨v,a,?_⟩
    by_cases l : v = o
    · exact Or.inl (.inl l)
    rcases c with rfl|c
    · exact Or.inl f
    rcases f with rfl|f
    · exact Or.inl (.inr c)
    exact Or.inr (mem_biUnion.mpr ⟨w,(G.mem_neighborFinset _ _).mpr f.symm,
      mem_erase.mpr ⟨l,(G.mem_neighborFinset _ _).mpr c.symm⟩⟩)
  obtain ⟨W,inst,X,Y,a,c,d,f,g,i⟩ := spokesTransfer V G D hD hd hr ho o B b k
  exact ⟨W,inst,X,Y,a,c,d,f,by omega,i⟩

end DiameterThree
