module

public import DiameterThree.Product
public import DiameterThree.Envelope

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

def orders (D : ℕ) := {n : ℕ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    Fintype.card W = n ∧ Bounded G D ∧ Three G}

lemma orders_bounded {D : ℕ} (hD : 7 ≤ D) : moore D ∈ upperBounds (orders D) := by
  rintro _ ⟨W,t,G,rfl,hd,hr⟩
  have u := mooreBound W G ⊥ D hD hd (by simpa)
  have null (J : SimpleGraph W) (e : J = ⊥) : #J.edgeFinset = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p
    induction p using Sym2.inductionOn with
    | _ i j =>
      intro t
      have z := SimpleGraph.mem_edgeFinset.mp t
      rw [e] at z
      exact z
  rw [null ⊥ rfl,zero_add] at u
  exact u

lemma order_pair {D : ℕ} (hD : 7 ≤ D) : 2 ∈ orders D := by
  let G : SimpleGraph (Fin 2) := ⊤
  refine ⟨Fin 2,inferInstance,G,Fintype.card_fin _,?_,?_⟩
  · intro i
    have e := SimpleGraph.degree_lt_card_verts (G := G) i
    rw [Fintype.card_fin] at e
    convert (e.le.trans (show 2 ≤ D by omega)) using 1
    congr 1; exact Subsingleton.elim _ _
  · intro x y
    exact ⟨x,y,.inl rfl,or_iff_not_imp_left.mpr (SimpleGraph.top_adj x y).mpr,.inl rfl⟩

lemma core_exists {D : ℕ} (hD : 7 ≤ D) :
    coreOrder D ∈ orders D ∧ 2 ≤ coreOrder D ∧ coreOrder D ≤ moore D := by
  have b : BddAbove (orders D) := ⟨moore D,orders_bounded hD⟩
  have a : coreOrder D ∈ orders D := Nat.sSup_mem ⟨2,order_pair hD⟩ b
  exact ⟨a,le_csSup b (order_pair hD),orders_bounded hD a⟩

lemma sav_lower {n D b s : ℕ} {test : ℕ → ℕ → ℕ → Prop} (h : test n D b)
    (hs : b + s ≤ n) : s ≤ savings test n D := by
  unfold savings
  exact le_csSup ⟨n,by rintro i ⟨j,hj,_⟩; omega⟩ (show ∃ k, k + s ≤ n ∧ test n D k from ⟨b,hs,h⟩)

lemma sav_upper {n D s : ℕ} {test : ℕ → ℕ → ℕ → Prop}
    (h : ∀ b, test n D b → n ≤ b+s) : savings test n D ≤ s := by
  unfold savings
  by_cases e : {t : ℕ | ∃ b, b + t ≤ n ∧ test n D b}.Nonempty
  · refine csSup_le e ?_
    rintro i ⟨b,hb,t⟩
    have := h b t
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp e]
    simp

lemma sandwich (n D : ℕ) (hD : 7 ≤ D) :
    savings ConnectedWitness n D ≤ savings Witness n D ∧
    savings Witness n D ≤ min n (moore D) := by
  constructor
  · apply sav_upper
    intro b hb
    obtain ⟨W,t,G,H,a,c,_,e,f,g⟩ := hb
    by_cases z : n ≤ b
    · omega
    have u := sav_lower (show Witness n D b from ⟨W,t,G,H,a,c,e,f,g⟩)
      (show b+(n-b) ≤ n by omega)
    omega
  · refine le_min (sav_upper (by intros; omega)) (sav_upper ?_)
    rintro b ⟨W,t,G,H,rfl,c,_,f,g⟩
    exact (mooreBound W G H D hD c g).trans (Nat.add_le_add_right f _)

lemma attain {n d D : ℕ} (hd : 7 ≤ d) (hle : d ≤ D) (hn : coreOrder d ≤ n) :
    ConnectedWitness n D (d*(d-1)+(n-coreOrder d)) := by
  obtain ⟨⟨W,t,G,a,b,c⟩,h,_⟩ := core_exists hd
  have u := connectedTransfer W G d (by omega) b c
    (by omega) (n-coreOrder d)
  rw [a,Nat.add_sub_of_le hn] at u
  obtain ⟨V,inst,X,Y,j,k,l,o,p,r⟩ := u
  exact ⟨V,inst,X,Y,j,(fun v => (k v).trans hle),l,o,p,r⟩

lemma core_lower {n d D : ℕ} (hd : 7 ≤ d) (hle : d ≤ D) (hn : coreOrder d ≤ n) :
    coreOrder d - d*(d-1) ≤ savings ConnectedWitness n D := by
  by_cases z : coreOrder d ≤ d*(d-1)
  · omega
  exact sav_lower (attain hd hle hn) (by omega)

/-- Comparison with the largest diameter-three core of bounded degree. See `thm:extremal`. -/
theorem extremal (n D : ℕ) (hD : 7 ≤ D) (hn : coreOrder D ≤ n) :
    coreOrder D - D*(D-1) ≤ savings ConnectedWitness n D ∧
    savings ConnectedWitness n D ≤ savings Witness n D ∧
    savings Witness n D ≤ min n (moore D) :=
  ⟨core_lower hD le_rfl hn,sandwich n D hD⟩

lemma clique_savings {n D : ℕ} (hn : 0 < n) (hd : n ≤ D+1) :
    n ≤ savings ConnectedWitness n D := by
  let G : SimpleGraph (Fin n) := ⊤
  let _ : NeZero n := ⟨hn.ne'⟩
  have z : Three G := fun i j =>
    ⟨i,j,.inl rfl,or_iff_not_imp_left.mpr (SimpleGraph.top_adj i j).mpr,.inl rfl⟩
  have b : Bounded G D := by
    intro i
    have e := SimpleGraph.degree_lt_card_verts (G := G) i
    rw [Fintype.card_fin] at e
    convert (show G.degree i ≤ D by omega) using 1
    congr 1; exact Subsingleton.elim _ _
  have null (J : SimpleGraph (Fin n)) (e : J = ⊥) : #J.edgeFinset = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p
    induction p using Sym2.inductionOn with
    | _ i j =>
      intro t
      have a := SimpleGraph.mem_edgeFinset.mp t
      rw [e] at a
      exact a
  exact sav_lower (b := 0) ⟨Fin n,inferInstance,G,⊥,Fintype.card_fin _,b,three_conn z,
    fun _ _ h => False.elim h,(null _ rfl).le,by simpa⟩ (by simp)

lemma moore_cube {D : ℕ} (hd : 7 ≤ D) : moore D ≤ D^3 := by
  have h : (7:ℝ) ≤ D := by exact_mod_cast hd
  have e : (moore D : ℝ) ≤ (D:ℝ)^3 := by
    rw [volume_cast D (by omega),volume]
    nlinarith
  exact_mod_cast e

lemma scale {n D m : ℕ} (hm : m ≤ D) (hn : m^3 ≤ n) :
    ∃ d, m ≤ d ∧ d ≤ D ∧ d^3 ≤ n ∧ min n (D^3) ≤ (d+1)^3 := by
  let P := fun i : ℕ => i^3 ≤ n
  let d := Nat.findGreatest P D
  refine ⟨d, Nat.le_findGreatest hm (show P m from hn), Nat.findGreatest_le D,
    Nat.findGreatest_spec hm (show P m from hn),?_⟩
  by_cases h : d+1 ≤ D
  · have e : ¬ P (d+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self d) h
    exact (min_le_left _ _).trans (le_of_not_ge e)
  · exact (min_le_right _ _).trans (Nat.pow_le_pow_left (by omega) _)

end DiameterThree
