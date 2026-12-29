module

public import DiameterThree.Charge

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

omit [Fintype V] in
private lemma paths (R : SimpleGraph V) (hr : Three R) (x y : V) :
    x = y ∨ ∃ u v, R.Adj u x ∧ Step R u v ∧ R.Adj v y := by
  have one : R.Adj x y → ∃ u v, R.Adj u x ∧ Step R u v ∧ R.Adj v y :=
    fun a => ⟨y, x, a.symm, Or.inr a.symm, a⟩
  obtain ⟨u, v, (rfl | a), (rfl | b), (rfl | c)⟩ := hr x y
  · exact Or.inl rfl
  · exact Or.inr (one c)
  · exact Or.inr (one b)
  · exact Or.inr ⟨v, v, b.symm, Or.inl rfl, c⟩
  · exact Or.inr (one a)
  · exact Or.inr ⟨u, u, a.symm, Or.inl rfl, c⟩
  · exact Or.inr ⟨u, u, a.symm, Or.inl rfl, b⟩
  · exact Or.inr ⟨u, v, a.symm, Or.inr b, c⟩

private lemma countPairs (G H : SimpleGraph V) (X : Finset V) (hr : Three (G ⊔ H)) :
    X.card^2 ≤ X.card + ((∑ v, hits (G ⊔ H) X v * hits (G ⊔ H) X v) +
      traffic G (hits (G ⊔ H) X) + traffic H (hits (G ⊔ H) X)) := by
  let R := G ⊔ H
  let c := hits R X
  let B := fun u => X.filter (R.Adj u)
  have hB (u : V) : #(B u) = c u := by
    unfold B c hits
    congr 1
    ext
    simp
  let W := fun p : V × V => if Step R p.1 p.2 then B p.1 ×ˢ B p.2 else ∅
  let I : Finset (V × V) := univ ×ˢ univ
  let diag := fun x : V => (x,x)
  have sub : X ×ˢ X ⊆ X.image diag ∪ I.biUnion W := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    rcases paths R hr x y with rfl | ⟨u,v,a,b,e⟩
    · exact mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩)
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨(u,v), mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
      simp only [W, ite_eq_left b]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,a⟩, mem_filter.mpr ⟨hy,e⟩⟩
  have lim : ∑ p ∈ I, #(W p) ≤
      (∑ v, c v * c v) + traffic G c + traffic H c := by
    unfold I traffic
    rw [sum_product]
    simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [show c u * c u = ∑ v, if u = v then c u * c v else 0 by simp,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    change #(if Step R u v then B u ×ˢ B v else ∅) ≤ _
    split
    · rw [card_product, hB, hB]
      rename_i a
      rcases a with rfl | e
      · simp
      · rcases (SimpleGraph.sup_adj G H _ _).mp e with e | e <;> simp [e]; omega
    · simp
  rw [sq, ← card_product]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_biUnion_le.trans lim)))

private lemma totalHits (R : SimpleGraph V) (X : Finset V) :
    ∑ u, hits R X u = ∑ x ∈ X, R.degree x := by
  simp_rw [hits, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [R.adj_comm _ x]
  rw [sum_boole, ← R.neighborFinset_eq_filter]
  simp

/-- Counting ordered pairs of representatives by their middle step. See `lem:coverage`. -/
theorem coverage (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (X : Finset V) (hd : Bounded G D) (ht : Thin H X) (hr : Three (G ⊔ H)) :
    (∀ v, hits (G ⊔ H) X v ≤ D+1) ∧
    (∑ v, hits (G ⊔ H) X v) ≤ X.card*(D+1) ∧
    X.card^2 ≤ X.card + (D+1)^3*X.card + traffic H (hits (G ⊔ H) X) := by
  let R := G ⊔ H
  let c := hits R X
  have cap (v : V) : c v ≤ D+1 := by
    have sub : X.filter (R.Adj v) ⊆ G.neighborFinset v ∪ X.filter (H.Adj v) := by
      intro u hu
      obtain ⟨hu,a⟩ := mem_filter.mp hu
      rcases (SimpleGraph.sup_adj G H _ _).mp a with b | b
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr b)
      · exact mem_union_right _ (mem_filter.mpr ⟨hu,b⟩)
    have hcv : c v = #(X.filter (R.Adj v)) := by
      unfold c hits
      congr 1
      ext
      simp
    rw [hcv]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (by simpa using hd v) (ht.2 v)))
  have mass : ∑ u, c u ≤ X.card*(D+1) := by
    unfold c
    rw [totalHits, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have b := card_union_le (G.neighborFinset x) (H.neighborFinset x)
    rw [← SimpleGraph.neighborFinset_sup] at b
    rw [SimpleGraph.card_neighborFinset_eq_degree] at b
    have e := b.trans (Nat.add_le_add (hd x) (ht.1 x hx))
    convert e using 1
    unfold R
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨cap, mass, ?_⟩
  have diag : ∑ u, c u * c u ≤ (D+1) * ∑ u, c u := by
    rw [mul_sum]
    exact sum_le_sum fun u _ => Nat.mul_le_mul_right _ (cap u)
  have trafficG : traffic G c ≤ D * (D+1) * ∑ u, c u := by
    unfold traffic
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    calc
      _ ≤ ∑ _v ∈ G.neighborFinset u, c u * (D+1) :=
        sum_le_sum fun v _ => Nat.mul_le_mul_left _ (cap v)
      _ = G.degree u * (c u * (D+1)) := by simp
      _ ≤ D * (c u * (D+1)) := Nat.mul_le_mul_right _ (hd u)
      _ = D * (D+1) * c u := by ring
  apply (countPairs G H X hr).trans
  rw [← add_assoc]
  refine Nat.add_le_add_right ?_ _
  apply Nat.add_le_add_left
  change (∑ v, c v * c v) + traffic G c ≤ _
  linarith [Nat.mul_le_mul_left ((D+1)^2) mass]

end DiameterThree
