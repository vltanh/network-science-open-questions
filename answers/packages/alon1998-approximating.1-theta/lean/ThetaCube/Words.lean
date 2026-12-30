module

public import ThetaCube.Density

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaCube



private lemma basic {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V)
    (k : ℕ) : (words R S k).card ≤ S.card^k := by
  have h : words R S k ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro f hf
    exact Fintype.mem_piFinset.mpr (mem_filter.mp hf).2.1
  simpa only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] using card_le_card h

private lemma branch {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V)
    (k : ℕ) (i : Fin (k+1)) (v : V) :
    ((words R S (k+1)).filter (fun f => f i = v)).card ≤
      (words R (keep R S v) k).card := by
  apply card_le_card_of_injOn (fun f j => f (i.succAbove j))
  · intro f hf
    obtain ⟨hf',hv⟩ := mem_filter.mp hf
    obtain ⟨hs,hR⟩ := (mem_filter.mp hf').2
    refine mem_filter.mpr ⟨mem_univ _,fun j => ?_, fun a b => hR _ _⟩
    exact mem_filter.mpr ⟨hs _,hv ▸ hR i (i.succAbove j)⟩
  · intro f hf g hg he
    funext j
    by_cases h : j=i
    · subst j
      exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun he z

/-- The number of ordered words avoiding a relation drops after successive restrictions. See `thm:word`. -/
theorem wordBound {V : Type} [Fintype V] (R : V → V → Prop)
    (b c k t : ℕ) (q : ℝ) (ht : thinning R b (2*q-1)) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Fintype.card V ≤ b*c) (S : Finset V) (hs : q^t * S.card ≤ (b : ℝ)) :
    (words R S k).card ≤ b^k * (1+k*c)^t := by
  induction t generalizing k S with
  | zero =>
    simp only [pow_zero, one_mul, mul_one] at hs ⊢
    exact (basic R S k).trans (Nat.pow_le_pow_left (by exact_mod_cast hs) k)
  | succ t ih =>
    cases k with
    | zero =>
      simpa using basic R S 0
    | succ k =>
      obtain ⟨L,hl,hx,hv⟩ := smallKeep R b q ht hq S
      have H (A : Finset V) (h : (A.card : ℝ) ≤ q*S.card) :
          q^t * A.card ≤ (b : ℝ) := by
        rw [pow_succ,mul_assoc] at hs
        exact (mul_le_mul_of_nonneg_left h (pow_nonneg hq _)).trans hs
      have hL : q^t * L.card ≤ (b : ℝ) := by
        rcases hx with h|h
        · exact H L h
        · exact le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq hu))
            (by exact_mod_cast h)
      let I := (univ : Finset (Fin (k+1))) ×ˢ (S \ L)
      let E (p : Fin (k+1) × V) := (words R S (k+1)).filter fun f => f p.1 = p.2
      have hI : I.card ≤ (k+1)*(b*c) := by
        simp only [I,card_product,card_univ,Fintype.card_fin]
        exact Nat.mul_le_mul_left _ ((card_le_univ _).trans hc)
      have he : words R S (k+1) ⊆ words R L (k+1) ∪ I.biUnion E := by
        intro f hf
        obtain ⟨ha,hf'⟩ := (mem_filter.mp hf).2
        by_cases h : ∀ i, f i ∈ L
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,hf'⟩)
        push Not at h
        obtain ⟨i,hi⟩ := h
        refine mem_union_right _ (mem_biUnion.mpr ⟨(i,f i),?_,mem_filter.mpr ⟨hf,rfl⟩⟩)
        exact mem_product.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨ha i,hi⟩⟩
      have hf (p : Fin (k+1) × V) (hp : p ∈ I) :
          (E p).card ≤ b^k*(1+(k+1)*c)^t := by
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (mem_product.mp hp).2
        refine (branch R S k p.1 p.2).trans ((ih k _ (H _ (hv _ h₁ h₂))).trans ?_)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_left (Nat.mul_le_mul_right c (Nat.le_succ k)) _) t)
      refine (card_le_card he).trans ((card_union_le _ _).trans ?_)
      have hU : (I.biUnion E).card ≤ (k+1)*(b*c)*(b^k*(1+(k+1)*c)^t) := by
        refine card_biUnion_le.trans ((sum_le_sum hf).trans ?_)
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hI
      refine (Nat.add_le_add (ih (k+1) L hL) hU).trans ?_
      rw [pow_succ _ t, pow_succ b k]
      exact le_of_eq (by ring)

private lemma avoids {V : Type} [Fintype V] {R : V → V → Prop} {k : ℕ}
    {f : Fin k → V} (hf : f ∈ words R univ k) : Avoid R f :=
  (mem_filter.mp hf).2.2

/-- Projecting words to coordinates bounds the number avoiding a disjunctive product. See `lem:product`. -/
theorem productCount {V : Type} [Fintype V] (R : V → V → Prop) (m k : ℕ) :
    (words (anyEdge R m) univ k).card ≤ (words R univ k).card ^ m := by
  have h : (words (anyEdge R m) univ k).card ≤
      (Fintype.piFinset (fun _ : Fin m => words R univ k)).card := by
    apply card_le_card_of_injOn (fun f j i => f i j)
    · intro f hf
      have hX := avoids hf
      refine Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr
        ⟨mem_univ _,fun _ => mem_univ _,fun a b h => hX a b ⟨j,h⟩⟩)
    · intro f hf g hg he
      exact funext fun i => funext fun j => congrFun (congrFun he j) i
  simpa only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] using h

end ThetaCube
